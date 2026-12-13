/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.BcsAugment
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BCS Augmented Verifier Readout and Exact Equivalence with `bcsVerify`

This module connects `Cslib.Crypto.QROM.bcsVerifyAugment` to `Cslib.Crypto.QROM.BcsVerifierReadout`
and `Cslib.Crypto.Protocols.BCS.bcsVerify`, proving exact Boolean agreement between the
pure-register verifier check `bcsVerifyFromAcc` and `bcsVerify`, unconditional oracle-readout
consistency `bcsVerifyAugment_hsupp`, and straight-line `iopVerify` acceptance on collision-free
compressed databases ([CMS2019]; [Zhandry2019]).

## Main definitions

* `Cslib.Crypto.QROM.merkleInputAt`: sequential Merkle hash input at level `lvl` along an opening
  path.
* `Cslib.Crypto.QROM.bcsAugReadout`: `BcsVerifierReadout` instance for `bcsVerifyAugment`.

## Main results

* `Cslib.Crypto.QROM.merkleInputs_take_eq_merkleInputAt`,
  `Cslib.Crypto.QROM.merkleRootOfPath_eq_merkleInputAt`: correspondence between `merkleInputAt` and
  `Cslib.Crypto.merkleInputs` / `merkleRootOfPath`.
* `Cslib.Crypto.QROM.bcsVerifyFromAcc_eq_bcsVerify`: exact Boolean agreement between
  `bcsVerifyFromAcc` and `Cslib.Crypto.Protocols.BCS.bcsVerify`.
* `Cslib.Crypto.QROM.bcsVerifyAugment_hsupp`: unconditional oracle-readout support consistency for
  `bcsVerifyAugment`.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Turing.MultiTapeTM
open scoped BigOperators

section MerkleStep

/-- Sequential Merkle hash input at level `lvl` (`0 ≤ lvl ≤ d`) for `(leaf, idx, path)` under
deterministic hash function `hTree`. -/
@[expose] def merkleInputAt (hTree : List Bool → List Bool) (leaf : List Bool) (idx : ℕ)
    (path : List (List Bool)) : ℕ → List Bool
  | 0 => leaf
  | t + 1 =>
    let node := hTree (merkleInputAt hTree leaf idx path t)
    let sib := path.getD t []
    if (idx / 2 ^ t) % 2 = 0 then
      encProd encBits encBits (node, sib)
    else
      encProd encBits encBits (sib, node)

/-- Head of `merkleInputs` on `path.take t` equals `merkleInputAt ... t`, and every element of
`merkleInputs` on `path.take t` equals `merkleInputAt ... l` for some `l ≤ t`. -/
theorem merkleInputs_take_eq_merkleInputAt (hTree : List Bool → List Bool) (leaf : List Bool)
    (idx : ℕ) (path : List (List Bool)) :
    ∀ t ≤ path.length,
      (merkleInputs (fun _ => hTree) [] leaf idx (path.take t)).headD [] =
        merkleInputAt hTree leaf idx path t ∧
      ∀ q ∈ merkleInputs (fun _ => hTree) [] leaf idx (path.take t),
        ∃ l ≤ t, q = merkleInputAt hTree leaf idx path l := by
  intro t ht
  induction t with
  | zero =>
    simp only [List.take_zero, merkleInputs, List.foldl_nil, List.headD_cons, merkleInputAt,
      List.mem_singleton, Nat.le_zero, exists_eq_left, true_and]
    intro q hq
    exact hq
  | succ t ih =>
    obtain ⟨hhead, hmem⟩ := ih (Nat.le_of_succ_le ht)
    have hlt : t < path.length := ht
    have htake : path.take (t + 1) = path.take t ++ [path[t]'hlt] :=
      List.take_succ_eq_append_getElem hlt
    have hsib : path.getD t [] = path[t]'hlt := List.getD_eq_getElem path [] hlt
    have hsnd := snd_foldl_merkleInputsStep (H := fun _ => hTree) (k := []) leaf idx (path.take t)
    rw [List.length_take_of_le (Nat.le_of_lt hlt)] at hsnd
    rw [merkleInputs] at hhead
    have hstep : merkleInputs (fun _ => hTree) [] leaf idx (path.take (t + 1)) =
        merkleInputAt hTree leaf idx path (t + 1) ::
          merkleInputs (fun _ => hTree) [] leaf idx (path.take t) := by
      rw [merkleInputs, htake, List.foldl_concat]
      simp only [merkleInputsStep, merkleInputs, hsnd, hhead, merkleInputAt, hsib]
    rw [hstep]
    refine ⟨rfl, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hrest
    · exact ⟨t + 1, le_rfl, rfl⟩
    · obtain ⟨l, hl, rfl⟩ := hmem q hrest
      exact ⟨l, Nat.le_succ_of_le hl, rfl⟩

/-- `merkleRootOfPath` equals `hTree (merkleInputAt ... d)` when `path.length = d`. -/
theorem merkleRootOfPath_eq_merkleInputAt (hTree : List Bool → List Bool) (leaf : List Bool)
    (idx : ℕ) {path : List (List Bool)} {d : ℕ} (hlen : path.length = d) :
    merkleRootOfPath (fun _ => hTree) [] leaf idx path =
      hTree (merkleInputAt hTree leaf idx path d) := by
  have h := (merkleInputs_take_eq_merkleInputAt hTree leaf idx path d hlen.ge).1
  rw [← hlen, List.take_length] at h
  rw [merkleRootOfPath, h, hlen]

end MerkleStep

section BcsAugReadout

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}

private theorem bcsMtIdx_lt {i K lvl d : ℕ} (hiK : i < K) (hlvl : lvl < d + 1) :
    i * (d + 1) + lvl < K * (d + 1) :=
  calc i * (d + 1) + lvl < i * (d + 1) + (d + 1) := Nat.add_lt_add_left hlvl _
    _ = (i + 1) * (d + 1) := by ring
    _ ≤ K * (d + 1) := Nat.mul_le_mul_right (d + 1) hiK

private theorem bcsMtIdx_div (i : ℕ) {lvl d : ℕ} (hlvl : lvl < d + 1) :
    (i * (d + 1) + lvl) / (d + 1) = i := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt hlvl, add_zero]

private theorem bcsMtIdx_mod (i : ℕ) {lvl d : ℕ} (hlvl : lvl < d + 1) :
    (i * (d + 1) + lvl) % (d + 1) = lvl := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlvl]

private theorem bcsTrueMt_eq_merkleInputAt
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    {k_idx : ℕ} (hk : k_idx < K) {j : Fin r} {idx : Fin (2 ^ d)} {val : Sym}
    {path : List (List Bool)}
    (hget : ((iop.queries (stmt a) (bcsTrueChals stmt prf fsEnc H₂ a)).zip (prf a).openings)[k_idx]?
      = some ((j, idx), ⟨val, path⟩)) :
    let hTree : List Bool → List Bool := fun b => List.ofFn (H₁ (mtEnc b))
    ∀ (lvl : ℕ) (hlvl : lvl < d + 1),
      bcsMtStepInput iop encSym stmt prf a (bcsTrueChals stmt prf fsEnc H₂ a)
          (bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a)
          ⟨k_idx * (d + 1) + lvl, bcsMtIdx_lt hk hlvl⟩ =
        merkleInputAt hTree (encSym val) idx.val path lvl ∧
      List.ofFn (bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a
          ⟨k_idx * (d + 1) + lvl, bcsMtIdx_lt hk hlvl⟩) =
        hTree (merkleInputAt hTree (encSym val) idx.val path lvl) := by
  intro hTree lvl hlvl
  induction lvl with
  | zero =>
    have hin : bcsMtStepInput iop encSym stmt prf a (bcsTrueChals stmt prf fsEnc H₂ a)
        (bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a)
        ⟨k_idx * (d + 1) + 0, bcsMtIdx_lt hk hlvl⟩ =
        merkleInputAt hTree (encSym val) idx.val path 0 := by
      simp only [bcsMtStepInput, bcsMtIdx_div k_idx hlvl, bcsMtIdx_mod k_idx hlvl, hget,
        merkleInputAt]
    exact ⟨hin, by rw [bcsTrueMt_apply, hin]⟩
  | succ t ih =>
    obtain ⟨_, hdig_t⟩ := ih (Nat.lt_of_succ_lt hlvl)
    have hprev_eq : (⟨k_idx * (d + 1) + (t + 1) - 1, by
        have := bcsMtIdx_lt hk hlvl
        omega⟩ : Fin (K * (d + 1))) =
        ⟨k_idx * (d + 1) + t, bcsMtIdx_lt hk (Nat.lt_of_succ_lt hlvl)⟩ :=
      Fin.ext (by dsimp only; omega)
    have hin : bcsMtStepInput iop encSym stmt prf a (bcsTrueChals stmt prf fsEnc H₂ a)
        (bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a)
        ⟨k_idx * (d + 1) + (t + 1), bcsMtIdx_lt hk hlvl⟩ =
        merkleInputAt hTree (encSym val) idx.val path (t + 1) := by
      simp only [bcsMtStepInput, bcsMtIdx_div k_idx hlvl, bcsMtIdx_mod k_idx hlvl, hget,
        hprev_eq, hdig_t, merkleInputAt]
    exact ⟨hin, by rw [bcsTrueMt_apply, hin]⟩

/-- **Exact Boolean Agreement**: on the accumulated `(bcsTrueChals, bcsTrueMt)` registers,
`bcsVerifyFromAcc` equals `Cslib.Crypto.Protocols.BCS.bcsVerify`. -/
theorem bcsVerifyFromAcc_eq_bcsVerify
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W) :
    bcsVerifyFromAcc iop stmt prf a
        (bcsTrueChals stmt prf fsEnc H₂ a)
        (bcsTrueMt (K := K) iop encSym stmt prf mtEnc fsEnc H₁ H₂ a) =
      bcsVerify iop (fun _ b => List.ofFn (H₁ (mtEnc b))) [] encSym
        (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a) := by
  unfold bcsVerifyFromAcc bcsVerify bcsTrueChals
  dsimp only
  congr 1
  congr 1
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  set qs := iop.queries (stmt a) (bcsChallenge (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a).roots)
  set pairs := qs.zip (prf a).openings
  have hlen_le : pairs.length ≤ K :=
    (show pairs.length ≤ qs.length by simp only [pairs, List.length_zip, Nat.min_le_left]).trans
      (hK a _)
  have hitem_iff (i : Fin pairs.length) :
      (let p := pairs[i]
      p.2.path.length == d && decide (p.1.2.val < 2 ^ d) &&
        p.2.path.all (fun s => s.length == ((prf a).roots p.1.1).length) &&
        if h : i.val * (d + 1) + d < K * (d + 1) then
          List.ofFn (bcsTrueMt (K := K) iop encSym stmt prf mtEnc fsEnc H₁ H₂ a
            ⟨i.val * (d + 1) + d, h⟩) == (prf a).roots p.1.1
        else false) = true ↔
      MerkleOpening.verify (fun _ b => List.ofFn (H₁ (mtEnc b))) [] encSym d
        ((prf a).roots pairs[i].1.1) pairs[i].1.2.val pairs[i].2 = true := by
    rcases hpair : pairs[i] with ⟨⟨j, idx⟩, ⟨val, path⟩⟩
    have hiK : i.val < K := Nat.lt_of_lt_of_le i.isLt hlen_le
    have hbound := bcsMtIdx_lt hiK (Nat.lt_succ_self d)
    have hget : pairs[i.val]? = some ((j, idx), ⟨val, path⟩) := by
      rw [List.getElem?_eq_getElem i.isLt]
      exact congrArg some hpair
    have hdig : List.ofFn (bcsTrueMt (K := K) iop encSym stmt prf mtEnc fsEnc H₁ H₂ a
        ⟨i.val * (d + 1) + d, hbound⟩) =
        List.ofFn (H₁ (mtEnc (merkleInputAt (fun b => List.ofFn (H₁ (mtEnc b)))
          (encSym val) idx.val path d))) :=
      (bcsTrueMt_eq_merkleInputAt (K := K) iop encSym stmt prf mtEnc fsEnc H₁ H₂ a hiK
        hget d (Nat.lt_succ_self d)).2
    simp only [hbound, ↓reduceDIte, MerkleOpening.verify, merkleVerify, Bool.and_eq_true,
      beq_iff_eq]
    constructor <;> rintro ⟨⟨⟨hplen, hidx⟩, hpath⟩, hrt⟩ <;>
      refine ⟨⟨⟨hplen, hidx⟩, hpath⟩, ?_⟩
    · rw [merkleRootOfPath_eq_merkleInputAt (fun b => List.ofFn (H₁ (mtEnc b)))
        (encSym val) idx.val hplen, ← hdig, hrt]
    · rw [hdig, ← merkleRootOfPath_eq_merkleInputAt (fun b => List.ofFn (H₁ (mtEnc b)))
        (encSym val) idx.val hplen, hrt]
  exact ⟨fun hall p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact (hitem_iff ⟨i, hi⟩).mp (hall ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)),
    fun hall i _ => (hitem_iff i).mpr (hall pairs[i] (List.getElem_mem i.isLt))⟩

/-- Unconditional oracle-readout consistency `hsupp` for `bcsVerifyAugment`. -/
theorem bcsVerifyAugment_hsupp
    [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype Chal] [AddCommGroup Chal] [Fintype W]
    (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) :
    let A_aug := bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A
    ∀ H₁ H₂ e, (A_aug.runAt H₁ H₂ A_aug.sched.length).ofLp e ≠ 0 →
      bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true →
      (∀ j : Fin r, H₂ (bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e) j) =
        bcsAugChals e j) ∧
      (∀ m : Fin (K * (d + 1)),
        bcsMtStepActive iop stmt prf (bcsAugOrig e) (bcsAugChals e) m →
        H₁ (mtEnc (bcsMtStepInput iop encSym stmt prf (bcsAugOrig e)
          (bcsAugChals e) (bcsAugMt e) m)) = bcsAugMt e m) := by
  intro A_aug H₁ H₂ e hnz _
  rw [bcsVerifyAugment_runAt_eq] at hnz
  have hex : ∃ a, bcsFinalEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc H₁ H₂ a =
      e := by
    by_contra hno
    push Not at hno
    exact hnz (pushState_apply_of_not_mem (A.runAt H₁ H₂ A.sched.length) hno)
  obtain ⟨a, rfl⟩ := hex
  refine ⟨fun j => ?_, fun m _ => ?_⟩
  · exact bcsChallenge_chainedFS_eq (H₂ ∘ fsEnc) (stmt a) (prf a).roots j
  · exact (bcsTrueMt_apply iop encSym stmt prf mtEnc fsEnc H₁ H₂ a m).symm

/-- Level-by-level trace membership for a single verified opening inside `bcsAug_haccept_iop`. -/
private theorem bcsAug_opening_levels [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (mt_acc : Fin (K * (d + 1)) → BitString σ)
    (D_MT : OracleDB ι_MT (BitString σ))
    (hmt : ∀ m : Fin (K * (d + 1)), bcsMtStepActive iop stmt prf a chals_acc m →
      D_MT (mtEnc (bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc m)) = some (mt_acc m))
    {i : ℕ} (hi : i < ((iop.queries (stmt a) chals_acc).zip (prf a).openings).length) (hiK : i < K)
    {j : Fin r} {idx : Fin (2 ^ d)} {val : Sym} {path : List (List Bool)}
    (hget : ((iop.queries (stmt a) chals_acc).zip (prf a).openings)[i]? =
      some ((j, idx), ⟨val, path⟩))
    (hplen : path.length = d) (hpath_len : ∀ s ∈ path, s.length = σ) :
    let hLoc : List Bool → List Bool := fun b =>
      match D_MT (mtEnc b) with | some y => List.ofFn y | none => []
    ∀ (lvl : ℕ) (hlvl : lvl < d + 1),
      bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc
          ⟨i * (d + 1) + lvl, bcsMtIdx_lt hiK hlvl⟩ =
        merkleInputAt hLoc (encSym val) idx.val path lvl ∧
      List.ofFn (mt_acc ⟨i * (d + 1) + lvl, bcsMtIdx_lt hiK hlvl⟩) =
        hLoc (merkleInputAt hLoc (encSym val) idx.val path lvl) ∧
      (merkleInputAt hLoc (encSym val) idx.val path lvl,
        hLoc (merkleInputAt hLoc (encSym val) idx.val path lvl)) ∈ dbToTrace toBits D_MT := by
  intro hLoc lvl
  induction lvl with
  | zero =>
    intro hlvl
    have hin : bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc
        ⟨i * (d + 1) + 0, bcsMtIdx_lt hiK hlvl⟩ = encSym val := by
      simp only [bcsMtStepInput, bcsMtIdx_div i hlvl, bcsMtIdx_mod i hlvl, hget]
    have hDm := hmt ⟨i * (d + 1) + 0, bcsMtIdx_lt hiK hlvl⟩
      (by simpa only [bcsMtStepActive, bcsMtIdx_div i hlvl] using hi)
    rw [hin] at hDm
    have hloc_eq : hLoc (encSym val) =
        List.ofFn (mt_acc ⟨i * (d + 1) + 0, bcsMtIdx_lt hiK hlvl⟩) := by simp only [hLoc, hDm]
    exact ⟨hin, hloc_eq.symm, (mem_dbToTrace_iff toBits D_MT _).mpr
      ⟨mtEnc (encSym val), _, hDm, Prod.ext (hmt_leaf val) hloc_eq.symm⟩⟩
  | succ t ih =>
    intro hlvl
    obtain ⟨_, hdig_t, _⟩ := ih (Nat.lt_of_succ_lt hlvl)
    have hprev_eq : (⟨i * (d + 1) + (t + 1) - 1, by
        have := bcsMtIdx_lt hiK hlvl
        omega⟩ : Fin (K * (d + 1))) =
        ⟨i * (d + 1) + t, bcsMtIdx_lt hiK (Nat.lt_of_succ_lt hlvl)⟩ :=
      Fin.ext (by dsimp only; omega)
    have hin : bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc
        ⟨i * (d + 1) + (t + 1), bcsMtIdx_lt hiK hlvl⟩ =
        merkleInputAt hLoc (encSym val) idx.val path (t + 1) := by
      simp only [bcsMtStepInput, bcsMtIdx_div i hlvl, bcsMtIdx_mod i hlvl, hget, hprev_eq, hdig_t,
        merkleInputAt]
    have hDm := hmt ⟨i * (d + 1) + (t + 1), bcsMtIdx_lt hiK hlvl⟩
      (by simpa only [bcsMtStepActive, bcsMtIdx_div i hlvl] using hi)
    rw [hin] at hDm
    have hloc_eq : hLoc (merkleInputAt hLoc (encSym val) idx.val path (t + 1)) =
        List.ofFn (mt_acc ⟨i * (d + 1) + (t + 1), bcsMtIdx_lt hiK hlvl⟩) := by simp only [hLoc, hDm]
    have hnode_len : (hLoc (merkleInputAt hLoc (encSym val) idx.val path t)).length = σ := by
      rw [← hdig_t, List.length_ofFn]
    have hsib_len : (path.getD t []).length = σ := by
      rw [List.getD_eq_getElem path [] (by omega)]
      exact hpath_len _ (List.getElem_mem _)
    have hbits : toBits (mtEnc (merkleInputAt hLoc (encSym val) idx.val path (t + 1))) =
        merkleInputAt hLoc (encSym val) idx.val path (t + 1) := by
      simp only [merkleInputAt]
      split_ifs <;> exact hmt_node (by omega) _ _ (by assumption) (by assumption)
    exact ⟨hin, hloc_eq.symm, (mem_dbToTrace_iff toBits D_MT _).mpr
      ⟨_, _, hDm, Prod.ext hbits hloc_eq.symm⟩⟩

private theorem bcsAug_opening_leaf_eq [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (mt_acc : Fin (K * (d + 1)) → BitString σ)
    (D_MT : OracleDB ι_MT (BitString σ))
    (hfree : TraceCollisionFree (dbToTrace toBits D_MT))
    (hmt : ∀ m : Fin (K * (d + 1)), bcsMtStepActive iop stmt prf a chals_acc m →
      D_MT (mtEnc (bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc m)) = some (mt_acc m))
    {i : ℕ} (hi : i < ((iop.queries (stmt a) chals_acc).zip (prf a).openings).length) (hiK : i < K)
    {j : Fin r} {idx : Fin (2 ^ d)} {val : Sym} {path : List (List Bool)}
    (hget : ((iop.queries (stmt a) chals_acc).zip (prf a).openings)[i]? =
      some ((j, idx), ⟨val, path⟩))
    (hplen : path.length = d) (hidx : decide (idx.val < 2 ^ d) = true)
    (hpath_len : ∀ s ∈ path, s.length = ((prf a).roots j).length)
    (hrt_eq : List.ofFn (mt_acc ⟨i * (d + 1) + d, bcsMtIdx_lt hiK (Nat.lt_succ_self d)⟩) =
      (prf a).roots j) :
    bcsExtractTable decSym defaultSym (dbToTrace toBits D_MT) d ((prf a).roots j) idx = val := by
  let hLoc : List Bool → List Bool := fun b =>
    match D_MT (mtEnc b) with | some y => List.ofFn y | none => []
  have hrt_len : ((prf a).roots j).length = σ := by rw [← hrt_eq, List.length_ofFn]
  have hlevels := bcsAug_opening_levels iop encSym stmt prf toBits mtEnc hmt_leaf hmt_node a
    chals_acc mt_acc D_MT hmt hi hiK hget hplen (fun s hs => by rw [hpath_len s hs, hrt_len])
  have hpath_in : PathQueriedInTrace (fun _ => hLoc) [] (dbToTrace toBits D_MT) idx.val
      (encSym val) path := fun q hq => by
    have hq' : q ∈ merkleInputs (fun _ => hLoc) [] (encSym val) idx.val (path.take d) := by
      rwa [show path.take d = path by rw [← hplen, List.take_length]]
    obtain ⟨l, hl, rfl⟩ := (merkleInputs_take_eq_merkleInputAt hLoc (encSym val) idx.val path d
      hplen.ge).2 q hq'
    exact (hlevels l (Nat.lt_succ_of_le hl)).2.2
  have hdig_top : List.ofFn (mt_acc ⟨i * (d + 1) + d, bcsMtIdx_lt hiK (Nat.lt_succ_self d)⟩) =
      hLoc (merkleInputAt hLoc (encSym val) idx.val path d) :=
    (hlevels d (Nat.lt_succ_self d)).2.1
  have hmv : merkleVerify (fun _ => hLoc) [] d ((prf a).roots j) idx.val (encSym val) path =
      true := by
    simp only [merkleVerify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨hplen, hidx⟩, hpath_len⟩, by
      rw [merkleRootOfPath_eq_merkleInputAt hLoc (encSym val) idx.val hplen, ← hdig_top, hrt_eq]⟩
  exact bcsExtractTable_eq_of_merkleVerify hdec defaultSym hfree hpath_in hmv

/-- If `bcsVerifyFromAcc` accepts, the compressed Merkle trace is collision-free, and every active
verifier Merkle query is recorded in `D_MT`, then `iopVerify` accepts `bcsExtractOracles`. -/
theorem bcsAug_haccept_iop [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (mt_acc : Fin (K * (d + 1)) → BitString σ)
    (D_MT : OracleDB ι_MT (BitString σ))
    (hacc : bcsVerifyFromAcc iop stmt prf a chals_acc mt_acc = true)
    (hfree : TraceCollisionFree (dbToTrace toBits D_MT))
    (hmt : ∀ m : Fin (K * (d + 1)), bcsMtStepActive iop stmt prf a chals_acc m →
      D_MT (mtEnc (bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc m)) = some (mt_acc m)) :
    iopVerify iop (stmt a) chals_acc
      (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (prf a).roots) = true := by
  simp only [bcsVerifyFromAcc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hacc
  obtain ⟨⟨hlen_eq, hall⟩, hdec_iop⟩ := hacc
  set qs := iop.queries (stmt a) chals_acc
  set pairs := qs.zip (prf a).openings
  have hlen_pairs : pairs.length = qs.length := by rw [List.length_zip, hlen_eq, min_self]
  rw [iopVerify, show iopAnswers iop (stmt a) chals_acc
        (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (prf a).roots) =
      (prf a).openings.map MerkleOpening.leaf from
    List.ext_getElem (by simpa only [iopAnswers, List.length_map] using hlen_eq.symm)
      fun i hi₁ hi₂ => by
        simp only [iopAnswers, List.length_map] at hi₁
        have hi_p : i < pairs.length := hlen_pairs ▸ hi₁
        have hitem := hall ⟨i, hi_p⟩ (List.mem_finRange ⟨i, hi_p⟩)
        rcases hpair : pairs[i] with ⟨⟨j, idx⟩, ⟨val, path⟩⟩
        have hpair_fin :
            ((iop.queries (stmt a) chals_acc).zip (prf a).openings)[(⟨i, hi_p⟩ :
              Fin pairs.length)] = ((j, idx), ⟨val, path⟩) := hpair
        have hiK : i < K := Nat.lt_of_lt_of_le hi_p (hlen_pairs.le.trans (hK a chals_acc))
        have hbound := bcsMtIdx_lt hiK (Nat.lt_succ_self d)
        simp only [hpair_fin, hbound, ↓reduceDIte, beq_iff_eq] at hitem
        obtain ⟨⟨⟨hplen, hidx⟩, hpath_len⟩, hrt_eq⟩ := hitem
        have hzip : (qs[i]'hi₁, (prf a).openings[i]'(by simpa only [List.length_map] using hi₂)) =
            ((j, idx), ⟨val, path⟩) := by
          rw [← hpair]
          exact List.getElem_zip.symm
        obtain ⟨hq_eq, hop_eq⟩ := Prod.mk.inj hzip
        simp only [iopAnswers, List.getElem_map, bcsExtractOracles]
        change bcsExtractTable decSym defaultSym (dbToTrace toBits D_MT) d
            ((prf a).roots (qs[i]'hi₁).1) (qs[i]'hi₁).2 =
          ((prf a).openings[i]'(by simpa only [List.length_map] using hi₂)).leaf
        rw [hq_eq, hop_eq]
        exact bcsAug_opening_leaf_eq iop encSym decSym hdec defaultSym stmt prf toBits mtEnc
          hmt_leaf hmt_node a chals_acc mt_acc D_MT hfree hmt hi_p hiK
          (by rw [List.getElem?_eq_getElem hi_p, hpair]) hplen hidx hpath_len hrt_eq]
  exact hdec_iop

/-- `BcsVerifierReadout` instance for `bcsVerifyAugment`. -/
@[expose] def bcsAugReadout [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K) :
    BcsVerifierReadout r d σ (K * (d + 1)) Stmt Wit Sym Chal ι_MT ι_FS
      (BcsAugWork r d σ K ι_MT ι_FS Chal W) iop decSym defaultSym toBits fsDecode where
  stmt e := stmt (bcsAugOrig e)
  prf e := prf (bcsAugOrig e)
  chals := bcsAugChals
  fsSlot e j := bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e) j
  mtActive e m := bcsMtStepActive iop stmt prf (bcsAugOrig e) (bcsAugChals e) m
  mtSlot e m := mtEnc (bcsMtStepInput iop encSym stmt prf (bcsAugOrig e)
    (bcsAugChals e) (bcsAugMt e) m)
  mtVal := bcsAugMt
  accept e := bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true
  hfs_decode e j := hfs_inv (bcsAugOrig e) j (bcsAugChals e)
  haccept_iop e D_MT hacc hfree hmt :=
    bcsAug_haccept_iop iop encSym decSym hdec defaultSym stmt prf toBits mtEnc hmt_leaf hmt_node hK
      (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) D_MT hacc hfree hmt

end BcsAugReadout

end Cslib.Crypto.QROM
