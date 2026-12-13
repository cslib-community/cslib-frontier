/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Auction.Workspace
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import CslibFrontier.Tactic.Realize

/-!
# Input scanning and unsigned cost-matrix initialization for Word-RAM auction

First-stage memory-client subroutines of Bertsekas's auction algorithm:

* `scanMaxProg`: scans the signed `n × n` input matrix at `matBase` for an entry magnitude bound
  `M ≤ maxMag`.
* `fillCProg`: reads each signed input entry and stores the shifted, scaled unsigned integer cost
  `ws.scale * (cost (i, j) + M)` in row-major order at `ws.bC`.

All inner iteration step functions and per-step `realize` certificates remain `private` to this
module.

## Main definitions

* `Cslib.Algorithms.WordRAM.Auction.ScanArgs`, `Cslib.Algorithms.WordRAM.Auction.encScanArgs`:
  two-word scan descriptor `(matBase, total)`.
* `Cslib.Algorithms.WordRAM.Auction.scanMaxProg`, `Cslib.Algorithms.WordRAM.Auction.ScanMaxSafe`:
  input-magnitude scan program and its safety predicate.
* `Cslib.Algorithms.WordRAM.Auction.fillCProg`, `Cslib.Algorithms.WordRAM.Auction.FillCProgSafe`:
  shifted-scaled matrix-fill program and its safety predicate.

## Main results

* `Cslib.Algorithms.WordRAM.Auction.scanMaxProg_realizes`,
  `Cslib.Algorithms.WordRAM.Auction.scanMaxProg_spec`: Word-RAM realization and specification
  of `scanMaxProg`.
* `Cslib.Algorithms.WordRAM.Auction.fillCProg_realizes`,
  `Cslib.Algorithms.WordRAM.Auction.fillC_spec`: Word-RAM realization and specification of
  `fillCProg`.
-/

namespace Cslib.Algorithms.WordRAM.Auction

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure

public section

/-- Arguments for scanning a contiguous `total`-word signed matrix starting at `matBase`. -/
structure ScanArgs where
  /-- Start address of the encoded signed matrix words. -/
  matBase : ℕ
  /-- Number of entries to scan (`n * n`). -/
  total : ℕ

/-- Faithful two-word encoding of `ScanArgs`. -/
word_enc_structure encScanArgs : ScanArgs where
  matBase : wordWords, total : wordWords

/-- Registered `WordEncoding` for `ScanArgs`. -/
instance : WordEncoding ScanArgs := ⟨2, encScanArgs⟩

end

private theorem pairIndex_of_lt {n k : ℕ} (hk : k < n * n) :
    ∃ i j : Fin n, i.val * n + j.val = k := by
  have hn_pos : 0 < n := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hk
  exact ⟨⟨k / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr hk⟩, ⟨k % n, Nat.mod_lt _ hn_pos⟩,
    by rw [Nat.mul_comm, Nat.div_add_mod]⟩

/-! ### Scanning input costs for `M ≤ maxMag` -/

private def scanMaxFoldStep (x : (Unit × ℕ) × ℕ) : Memory.Prog ℕ :=
  let mag := x.2 / 2
  pure (if x.1.2 < mag then mag else x.1.2)

public section

/-- Scan `d.total` `Signed.encode` words from `d.matBase`, returning `max |cost|`. -/
def scanMaxProg (d : ScanArgs) : Memory.Prog ℕ :=
  arrayFoldProg scanMaxFoldStep () d.matBase d.total 0

/-- Word-width safety predicate for `scanMaxProg`. -/
def ScanMaxSafe (w : ℕ) (d : ScanArgs) (_ : Memory.State) : Prop :=
  Fits w 2 ∧ Fits w (d.matBase + d.total)

/-- `realize` certificate for `scanMaxProg`. -/
theorem scanMaxProg_realizes :
    Realizes .exact scanMaxProg encScanArgs wordWords ScanMaxSafe (fun _ _ => 0) := by
  have hstep : Realizes .exact scanMaxFoldStep WordEncoding.encode WordEncoding.encode
      (fun w _ _ => Fits w 2) (fun _ _ => 0) := by
    unfold scanMaxFoldStep
    realize
    all_goals first | decide | exact h
  have hfold := realizes_arrayFoldProg (Env := Unit) (Acc := ℕ)
    (pre := fun w (((_, base), len), _) _ => Fits w 2 ∧ Fits w (base + len))
    hstep fun _ _ _ _ _ _ _ ⟨h2, hfit⟩ =>
      ⟨hfit, fun _ _ => True, trivial, fun _ _ _ _ => ⟨h2, rfl, trivial⟩⟩
  unfold scanMaxProg
  realize [hfold]
  · exact h.1
  · exact h.2

/-- Specification of `scanMaxProg`: preserves memory state, incurs cost `≤ n * n`, and bounds
every entry's magnitude by the returned `M ≤ maxM`. -/
theorem scanMaxProg_spec {w n matBase maxM : ℕ} {cost : Fin n × Fin n → ℤ}
    {s₀ : Memory.State}
    (hcost_mem : ∀ i j : Fin n,
      s₀.mem (matBase + (i.val * n + j.val)) = Signed.encode (cost (i, j)))
    (hmag : ∀ i j : Fin n, (cost (i, j)).natAbs ≤ maxM)
    (hfr : matBase + n * n ≤ s₀.frontier)
    (hfit2 : Fits w 2) (hfit_end : Fits w (matBase + n * n)) :
    let d : ScanArgs := ⟨matBase, n * n⟩
    let M := (Memory.spec 0).clientResult s₀ (scanMaxProg d)
    ScanMaxSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (scanMaxProg d)) ∧
      memoryCost (scanMaxProg d) s₀ ≤ n * n ∧
      (Memory.spec 0).clientState s₀ (scanMaxProg d) = s₀ ∧
      M ≤ maxM ∧ ∀ i j : Fin n, (cost (i, j)).natAbs ≤ M := by
  let d : ScanArgs := ⟨matBase, n * n⟩
  have hfold := arrayFoldProg_framed (w := w) (c := 0) (step := scanMaxFoldStep) (env := ())
    (base := matBase) (len := n * n) (init := 0) (s := s₀)
    (fun k curM => curM ≤ maxM ∧ ∀ idx < k, s₀.mem (matBase + idx) / 2 ≤ curM)
    hfr ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun k hk curM ⟨hle, hprev⟩ => by
      have hdiv_le : s₀.mem (matBase + k) / 2 ≤ maxM := by
        obtain ⟨i, j, hij⟩ := pairIndex_of_lt hk
        simpa [← hij, hcost_mem i j, Signed.encode_div_two] using hmag i j
      dsimp only [scanMaxFoldStep]
      refine Memory.FramedTriple.pure ⟨⟨?_, fun idx hidx => ?_⟩, rfl⟩
      · split_ifs <;> omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
        · have := hprev idx hlt
          split_ifs <;> omega
        · split_ifs <;> omega
  have hft : Memory.FramedTriple w s₀ (scanMaxProg d) (n * n) ∅ fun M t =>
      (M ≤ maxM ∧ ∀ idx < n * n, s₀.mem (matBase + idx) / 2 ≤ M) ∧ t = s₀ := by
    unfold scanMaxProg
    exact hfold.mono (by simp) fun _ _ => id
  obtain ⟨hv, hmc, -, ⟨hM_le, hprev⟩, hs_eq⟩ := framedTriple_iff_realization.mp hft
  exact ⟨⟨hfit2, hfit_end⟩, hv, hmc, hs_eq, hM_le, fun i j => by
    simpa [hcost_mem i j, Signed.encode_div_two] using
      hprev (i.val * n + j.val) (Cslib.Matrix.pairIndex_lt (i, j))⟩

end

/-! ### Filling the shifted, scaled unsigned cost matrix -/

private def fillCStep (x : AuctionWS × ℕ) : Memory.Prog ℕ := do
  let ws := x.1
  let idx := x.2
  let raw ← Memory.read (ws.matBase + idx)
  let mag := raw / 2
  let sign := raw % 2
  if sign = 0 then
    Memory.write (ws.bC + idx) (ws.scale * (ws.M + mag))
    pure (idx + 1)
  else
    Memory.write (ws.bC + idx) (ws.scale * (ws.M - mag))
    pure (idx + 1)

private abbrev FillCStepSafe (w : ℕ) (x : AuctionWS × ℕ) (s : Memory.State) : Prop :=
  let ws := x.1
  let idx := x.2
  let mag := s.mem (ws.matBase + idx) / 2
  Fits w 2 ∧ Fits w (ws.matBase + idx) ∧ Fits w (ws.bC + idx) ∧ Fits w (idx + 1) ∧
    mag ≤ ws.M ∧ Fits w (ws.M + mag) ∧ Fits w (ws.scale * (ws.M + mag))

private theorem fillCStep_realizes :
    Realizes .exact fillCStep (appendWords encAuctionWS wordWords) wordWords
      FillCStepSafe (fun _ _ => 0) := by
  unfold fillCStep
  realize
  all_goals
    rcases h with ⟨_, _, _, _, _, _, hfsc⟩
    first
    | assumption
    | omega
    | exact hfsc.of_le (Nat.mul_le_mul_left _ (by omega))

public section

/-- Populate the shifted, scaled unsigned cost matrix at `ws.bC[0..n*n)`. -/
def fillCProg (ws : AuctionWS) : Memory.Prog ℕ :=
  iterate fillCStep ws (ws.n * ws.n) 0

/-- Word-width safety predicate for `fillCProg`. -/
def FillCProgSafe (w : ℕ) (ws : AuctionWS) (s : Memory.State) : Prop :=
  Fits w (ws.n * ws.n) ∧ iterationSafe fillCStep FillCStepSafe w ws (ws.n * ws.n) 0 s

/-- `realize` certificate for `fillCProg`. -/
theorem fillCProg_realizes :
    Realizes .exact fillCProg encAuctionWS wordWords FillCProgSafe (fun _ _ => 0) := by
  unfold fillCProg
  realize [fillCStep_realizes]
  all_goals
    rcases h with ⟨_, _⟩
    assumption

/-- Specification of `fillCProg`: writes `ws.scale * (cost (i, j) + ws.M).toNat` row-major at
`ws.bC` in at most `2 * n * n` memory steps without touching outside addresses. -/
theorem fillC_spec {w : ℕ} (ws : AuctionWS) {cost : Fin ws.n × Fin ws.n → ℤ}
    (s₀ : Memory.State)
    (hsc : 1 ≤ ws.scale)
    (hdisj : ws.matBase + ws.n * ws.n ≤ ws.bC)
    (hfr : ws.bC + ws.n * ws.n ≤ s₀.frontier)
    (hcost_mem : ∀ i j : Fin ws.n,
      s₀.mem (ws.matBase + (i.val * ws.n + j.val)) = Signed.encode (cost (i, j)))
    (hM_ge : ∀ i j : Fin ws.n, (cost (i, j)).natAbs ≤ ws.M)
    (hfit2 : Fits w 2) (hfit_addr : Fits w (ws.bC + ws.n * ws.n))
    (hfit_val : Fits w (ws.scale * (2 * ws.M))) :
    let prog := fillCProg ws
    let s' := (Memory.spec 0).clientState s₀ prog
    FillCProgSafe w ws s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
      memoryCost prog s₀ ≤ 2 * (ws.n * ws.n) ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(ws.bC ≤ a ∧ a < ws.bC + ws.n * ws.n) → s'.mem a = s₀.mem a) ∧
      ∀ i j : Fin ws.n,
        s'.mem (ws.bC + (i.val * ws.n + j.val)) =
          ws.scale * (cost (i, j) + (ws.M : ℤ)).toNat := by
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s₀)
    (S := Set.Ico ws.bC (ws.bC + ws.n * ws.n))
    (body := fillCStep) (safe := FillCStepSafe) (d := ws) (n := ws.n * ws.n) (a₀ := 0)
    (c := 2)
    (Q := fun _ t => t.frontier = s₀.frontier ∧
      ∀ i j : Fin ws.n, t.mem (ws.bC + (i.val * ws.n + j.val)) =
        ws.scale * (cost (i, j) + (ws.M : ℤ)).toNat)
    (fun k idx t => idx = k ∧ t.frontier = s₀.frontier ∧
      ∀ i j : Fin ws.n, i.val * ws.n + j.val < k →
        t.mem (ws.bC + (i.val * ws.n + j.val)) =
          ws.scale * (cost (i, j) + (ws.M : ℤ)).toNat)
    ⟨rfl, rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk idx t ⟨hidx, hsfr, hfilled⟩ hmod => by
      subst idx
      obtain ⟨i₀, j₀, hij₀⟩ := pairIndex_of_lt hk
      have hraw : t.mem (ws.matBase + k) = Signed.encode (cost (i₀, j₀)) := by
        rw [hmod.2 _ (by omega) (by region_omega), ← hij₀, hcost_mem i₀ j₀]
      have hmag_le : t.mem (ws.matBase + k) / 2 ≤ ws.M := by
        simpa [hraw, Signed.encode_div_two] using hM_ge i₀ j₀
      have hf_sc : Fits w (ws.scale * (ws.M + t.mem (ws.matBase + k) / 2)) :=
        hfit_val.of_le (Nat.mul_le_mul_left _ (by omega))
      have hf_sub : Fits w (ws.scale * (ws.M - t.mem (ws.matBase + k) / 2)) :=
        hf_sc.of_le (Nat.mul_le_mul_left _ (by omega))
      refine ⟨⟨hfit2, by region_omega, by region_omega, by region_omega,
        hmag_le, hf_sc.of_le (Nat.le_mul_of_pos_left _ hsc), hf_sc⟩, ?_⟩
      have hpost (val : ℕ) (hval : val = ws.scale * (cost (i₀, j₀) + (ws.M : ℤ)).toNat) :
          k + 1 = k + 1 ∧ t.frontier = s₀.frontier ∧
          ∀ i j : Fin ws.n, i.val * ws.n + j.val < k + 1 →
            Function.update t.mem (ws.bC + k) val (ws.bC + (i.val * ws.n + j.val)) =
              ws.scale * (cost (i, j) + (ws.M : ℤ)).toNat := by
        refine ⟨rfl, hsfr, fun i j hij => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt' | heq
        · exact (Function.update_of_ne (by omega) _ _).trans (hfilled i j hlt')
        · rcases Cslib.Matrix.pairIndex_injective (a₁ := (i, j)) (a₂ := (i₀, j₀))
              (heq.trans hij₀.symm) with ⟨rfl, rfl⟩
          rw [heq, Function.update_self, hval]
      unfold fillCStep
      framed_walk <;>
      · rename_i hsign
        refine hpost _ ?_
        rw [hraw, Signed.encode_mod_two] at hsign
        rw [hraw, Signed.encode_div_two]
        have := hM_ge i₀ j₀
        split_ifs at hsign <;> exact congrArg _ (by omega))
    fun _ _ h _ => ⟨h.2.1, fun i j => h.2.2 i j (Cslib.Matrix.pairIndex_lt (i, j))⟩
  obtain ⟨hv, hmc, hfr', hmod, hfilled⟩ := Memory.FramedTriple.realization_of_frontier_eq hloop
  exact ⟨⟨by region_omega, hsafe⟩, hv, hmc, hfr',
    fun a ha => by_contra fun hne => ha (hmod a hne), hfilled⟩

end

end Cslib.Algorithms.WordRAM.Auction
