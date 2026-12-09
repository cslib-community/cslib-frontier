/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.FlattenScope
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg

/-!
# Deduplicated Output Scope Materialization (`buildOutScope`)

Deduplicates a flattened bucket-scope buffer backwards (`dedupFilterBack`) skipping the eliminated
variable `x`, producing `bucketOutScope x bucket` in exact canonical order.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.buildOutScope`: output-scope builder `Memory.Prog`.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private structure DedupArgs where
  x : ℕ
  flatPtr : ℕ
  flatLen : ℕ

private word_enc_structure encDedupArgs : DedupArgs where
  x : wordWords, flatPtr : wordWords, flatLen : wordWords

private instance : WordEncoding DedupArgs := ⟨3, encDedupArgs⟩

private def dedupBackBody (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((x, flatPtr), (flatLen, outEnd)) := p.1.1
  let pos := flatLen - 1 - p.1.2
  let outStart := outEnd - p.2
  let v ← Memory.read (flatPtr + pos)
  let inAcc ← memScan ⟨v, outStart, p.2⟩
  if v = x ∨ inAcc = 1 then
    pure p.2
  else
    Memory.write (outStart - 1) v
    pure (p.2 + 1)

private abbrev dedupBackBodySafe (w : ℕ) (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ)
    (_ : Memory.State) : Prop :=
  let ((_, flatPtr), (flatLen, outEnd)) := p.1.1
  Fits w 1 ∧ p.1.2 < flatLen ∧ flatLen ≤ outEnd ∧ p.2 ≤ p.1.2 ∧
    Fits w (flatPtr + flatLen) ∧ Fits w outEnd

private def dedupFilterBack (args : DedupArgs) : Memory.Prog (ℕ × ℕ) := do
  let outBuf ← Memory.allocDirty args.flatLen
  let outLen ← forRangeFoldProg dedupBackBody
    ((args.x, args.flatPtr), (args.flatLen, outBuf + args.flatLen)) args.flatLen 0
  pure (outBuf + args.flatLen - outLen, outLen)

private theorem dedupFilterBack_spec {w : ℕ} {args : DedupArgs} {flat : List ℕ} {W_out : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hflat : HoldsIn args.flatPtr flat s) (hlen : flat.length = args.flatLen)
    (hW : (flat.foldr (dedupStepPure args.x) []).length ≤ W_out)
    (hfit : Fits w (s.frontier + args.flatLen)) :
    let res := (Memory.spec 0).clientResult s (dedupFilterBack args)
    let s' := (Memory.spec 0).clientState s (dedupFilterBack args)
    let outScope := flat.foldr (dedupStepPure args.x) []
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dedupFilterBack args)) ∧
      s'.frontier = s.frontier + args.flatLen ∧
      PreservesBelow s.frontier s s' ∧
      s.frontier ≤ res.1 ∧
      res.2 = outScope.length ∧
      HoldsIn res.1 outScope s' ∧
      memoryCost (dedupFilterBack args) s ≤ 1 + args.flatLen * (2 + W_out) := by
  obtain ⟨x, flatPtr, flatLen⟩ := args
  dsimp only at hflat hlen hW hfit ⊢
  subst hlen
  let out (k : ℕ) := (flat.drop (flat.length - k)).foldr (dedupStepPure x) []
  have hout_le (k) : (out k).length ≤ W_out := by
    refine le_trans ?_ hW
    conv_rhs => rw [← List.take_append_drop (flat.length - k) flat, List.foldr_append]
    exact length_le_foldr_dedupStepPure x _ _
  have hfl := hflat.1
  have hloop := forRangeFoldProg_framed_triple (w := w) (body := dedupBackBody)
    (env := ((x, flatPtr), (flat.length, s.frontier + flat.length))) (n := flat.length)
    (c := 2 + W_out) (s := ⟨s.mem, s.frontier + flat.length⟩) (init := 0) (S := Set.Ici s.frontier)
    (fun k olen t => t.frontier = s.frontier + flat.length ∧ olen = (out k).length ∧
      (out k).length ≤ k ∧
      Block.HoldsList (s.frontier + flat.length - (out k).length) (out k) t.mem)
    ⟨rfl, by simp [out], by simp [out], by simpa [out] using Block.holdsList_nil _ _⟩
    (fun k hk olen t ⟨hfr, holen, hle, hacc⟩ hmod => by
      subst holen
      have hi : flat.length - 1 - k < flat.length := by omega
      have hv : t.mem (flatPtr + (flat.length - 1 - k)) = flat[flat.length - 1 - k] :=
        (hmod.2 _ (by dsimp only; omega) (by simp; omega)).trans (hflat.get _ hi)
      have hvfit : Fits w (t.mem (flatPtr + (flat.length - 1 - k))) :=
        hv ▸ hflat.get _ hi ▸ hwf.mem_fits _
      have hout : out (k + 1) = dedupStepPure x flat[flat.length - 1 - k] (out k) := by
        simp only [out, show flat.length - (k + 1) = flat.length - 1 - k by omega,
          List.drop_eq_getElem_cons hi, List.foldr_cons,
          show flat.length - 1 - k + 1 = flat.length - k by omega]
      have hms := memScan_framed (w := w) ⟨t.mem (flatPtr + (flat.length - 1 - k)),
        s.frontier + flat.length - (out k).length, (out k).length⟩ hacc rfl (by dsimp only; omega)
      have hW_k := hout_le k
      unfold dedupBackBody
      framed_triple
      · rename_i hc
        rw [hv] at hc
        rw [hout, dedupStepPure, ite_eq_left (by simpa using hc)]
        exact ⟨hfr, rfl, by omega, hacc⟩
      · rename_i hc
        rw [hv] at hc
        rw [hout, dedupStepPure, ite_eq_right (by simpa using hc), List.length_cons]
        refine ⟨hfr, rfl, by omega, Block.holdsList_cons_iff.mpr
          ⟨by rw [hv, Nat.sub_sub]; exact Function.update_self .., ?_⟩⟩
        rw [show s.frontier + flat.length - ((out k).length + 1) + 1 =
          s.frontier + flat.length - (out k).length by omega]
        exact hacc.frame fun a hlo _ => by update_simp)
    fun _ _ h _ => h
  obtain ⟨outLen, s', -, -, hloop', -, hfr, hl, hle, hh⟩ := hloop.exists_eq
  have hft : Memory.FramedTriple w s (dedupFilterBack ⟨x, flatPtr, flat.length⟩)
      (1 + flat.length * (2 + W_out)) (Set.Ici s.frontier) fun r t =>
        t.frontier = s.frontier + flat.length ∧ s.frontier ≤ r.1 ∧ r.2 = (out flat.length).length ∧
        HoldsIn r.1 (out flat.length) t := by
    unfold dedupFilterBack
    framed_triple
    · exact ⟨hfr, by omega, hl, ⟨by omega, hl ▸ hh⟩⟩
    · rw [Nat.mul_comm]
      omega
  obtain ⟨hv, hc, hmod, hfr', hlo, hlen', hh'⟩ := framedTriple_iff_realization.mp hft
  simp only [out, Nat.sub_self, List.drop_zero] at hlen' hh'
  exact ⟨hv, hfr', preservesBelow_of_modifies hmod (.refl le_rfl), hlo, hlen', hh', hc⟩

private theorem dedupFilterBack_realizes :
    Realizes .exact dedupFilterBack WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 1 ∧ args.flatPtr + args.flatLen ≤ s.frontier ∧
        Fits w (s.frontier + args.flatLen))
      (fun _ _ => 0) := by
  have hloop := realizes_forRangeFoldProg (Env := (ℕ × ℕ) × (ℕ × ℕ)) (Acc := ℕ)
    (body := dedupBackBody) (bodySafe := dedupBackBodySafe)
    (by
      unfold dedupBackBody
      realize [memScan_realizes]
      all_goals
        rcases d with ⟨⟨⟨⟨x, flatPtr⟩, ⟨flatLen, outEnd⟩⟩, k⟩, outLen⟩
        obtain ⟨h1, hk, hle, hout, hflat, hend⟩ := h
        dsimp only at *
        first | exact h1 | omega | fits)
    fun _ _ => (memoryCost_bind' ..).symm ▸ Nat.le_add_right 1 _
  have hstep {env : (ℕ × ℕ) × (ℕ × ℕ)} {k outLen : ℕ} {t : Memory.State} (hle : outLen ≤ k) :
      (Memory.spec 0).clientResult t (dedupBackBody ((env, k), outLen)) ≤ k + 1 := by
    unfold dedupBackBody
    simp only [StateTransitionSpec.clientResult_bind, clientResult_read]
    split_ifs <;>
      simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure] <;>
      omega
  unfold dedupFilterBack
  realize [hloop]
  · exact h.2.2
  · obtain ⟨h1, hflat_b, hfit⟩ := h
    exact forRangeFoldSafe_of_inv (fun k outLen _ => outLen ≤ k) le_rfl
      fun k hk outLen _ hle =>
        ⟨⟨h1, hk, Nat.le_add_left .., hle, by fits, hfit⟩, hstep hle⟩
  · have hle := forRangeFoldProg_inv (body := dedupBackBody)
      (env := ((d.x, d.flatPtr), (d.flatLen, s.frontier + d.flatLen)))
      (n := d.flatLen) (init := 0) (s := ⟨s.mem, s.frontier + d.flatLen⟩)
      (fun k outLen _ => outLen ≤ k) le_rfl fun _ _ _ _ hle => hstep hle
    omega

/-- Arguments `(x, bucketPtr, bucketLen)` for `buildOutScope`. -/
structure BuildOutScopeArgs where
  /-- Field `x` of `BuildOutScopeArgs`. -/
  x : ℕ
  /-- Field `bucketPtr` of `BuildOutScopeArgs`. -/
  bucketPtr : ℕ
  /-- Field `bucketLen` of `BuildOutScopeArgs`. -/
  bucketLen : ℕ

/-- Faithful three-word encoding of `BuildOutScopeArgs`. -/
word_enc_structure encBuildOutScopeArgs : BuildOutScopeArgs where
  x : wordWords, bucketPtr : wordWords, bucketLen : wordWords

instance : WordEncoding BuildOutScopeArgs := ⟨3, encBuildOutScopeArgs⟩

/-- Materialize the deduplicated output scope `bucketOutScope x bucket`. -/
def buildOutScope (args : BuildOutScopeArgs) : Memory.Prog (ℕ × ℕ) :=
  sumScopeLen ⟨args.bucketPtr, args.bucketLen⟩ >>= fun flatLen =>
  flattenScopes ⟨args.bucketPtr, args.bucketLen, flatLen⟩ >>= fun flatPtr =>
  dedupFilterBack ⟨args.x, flatPtr, flatLen⟩

theorem buildOutScope_spec {w : ℕ} {args : BuildOutScopeArgs}
    {bucket : List (FactorTable ℕ ℕ)} {maxScope W_out : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hb : HoldsFactorList args.bucketPtr bucket s) (hlen : bucket.length = args.bucketLen)
    (hmax : ∀ f ∈ bucket, f.scope.length ≤ maxScope)
    (hW : (bucketOutScope args.x bucket).length ≤ W_out)
    (hfit : Fits w (s.frontier + 2 * (args.bucketLen * maxScope))) :
    let res := (Memory.spec 0).clientResult s (buildOutScope args)
    let s' := (Memory.spec 0).clientState s (buildOutScope args)
    let outScope := bucketOutScope args.x bucket
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (buildOutScope args)) ∧
      s'.frontier ≤ s.frontier + 2 * (args.bucketLen * maxScope) ∧
      PreservesBelow s.frontier s s' ∧
      s.frontier ≤ res.1 ∧
      res.2 = outScope.length ∧
      HoldsIn res.1 outScope s' ∧
      memoryCost (buildOutScope args) s ≤
        2 + args.bucketLen * (3 + 2 * maxScope + maxScope * (2 + W_out)) := by
  dsimp only
  unfold buildOutScope
  have hK_le : (bucket.flatMap FactorTable.scope).length ≤ args.bucketLen * maxScope :=
    hlen ▸ List.length_flatMap_le hmax
  have hss_cost := sumScopeLen_cost ⟨args.bucketPtr, args.bucketLen⟩ s
  obtain ⟨hfl_val, hfl_fr, hfl_pres, hfl_res, hfl_holds, hfl_cost⟩ :=
    flattenScopes_spec (w := w) (args := ⟨args.bucketPtr, args.bucketLen, _⟩) hwf hb hlen rfl hmax
      (by dsimp only; fits)
  have hwf₁ := wellFormed_clientState hwf hfl_val
  rw [validHistory_bind', StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientState_bind, sumScopeLen_state, sumScopeLen_result hb hlen,
    validHistory_bind', StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientState_bind, hfl_res, bucketOutScope_eq_foldr]
  rw [hfl_res] at hfl_holds
  set s₁ := (Memory.spec 0).clientState s (flattenScopes ⟨args.bucketPtr, args.bucketLen,
    (bucket.flatMap FactorTable.scope).length⟩)
  obtain ⟨hdd_val, hdd_fr, hdd_pres, hdd_lo, hdd_len, hdd_holds, hdd_cost⟩ :=
    dedupFilterBack_spec (w := w) (args := ⟨args.x, s.frontier, _⟩) hwf₁ hfl_holds rfl
      (bucketOutScope_eq_foldr args.x bucket ▸ hW) (by dsimp only at hfl_fr ⊢; fits)
  dsimp only at hss_cost hfl_cost hdd_cost hfl_fr hdd_fr
  refine ⟨⟨sumScopeLen_valid hb hlen, hfl_val, hdd_val⟩, by omega,
    hfl_pres.trans_frontier hdd_pres, hfl_pres.2.1.trans hdd_lo, hdd_len, hdd_holds, ?_⟩
  prog_cost
  rw [sumScopeLen_state, sumScopeLen_result hb hlen, hfl_res]
  have hK_cost := Nat.mul_le_mul_right (2 + W_out) hK_le
  nlinarith

theorem buildOutScope_realizes :
    Realizes .exact buildOutScope WordEncoding.encode WordEncoding.encode
      (fun w args s =>
        Fits w 1 ∧
        ∃ bucket, bucket.length = args.bucketLen ∧ HoldsFactorList args.bucketPtr bucket s ∧
          Fits w (s.frontier + 2 * (bucket.flatMap FactorTable.scope).length))
      (fun _ _ => 0) := by
  unfold buildOutScope
  realize [sumScopeLen_realizes, flattenScopes_realizes, dedupFilterBack_realizes]
  · obtain ⟨_, bucket, hlen, hb, hfit⟩ := h
    exact ⟨bucket, hlen, hb, by fits⟩
  · obtain ⟨_, bucket, hlen, hb, hfit⟩ := h
    rw [sumScopeLen_state, sumScopeLen_result hb hlen]
    fits
  · obtain ⟨_, bucket, hlen, hb, _⟩ := h
    rw [sumScopeLen_state, sumScopeLen_result hb hlen]
    exact ⟨bucket, hlen, hb, rfl⟩
  · exact h.1
  all_goals
    obtain ⟨_, bucket, hlen, hb, hfit⟩ := h
    have hscK : ∀ f ∈ bucket, f.scope.length ≤ (bucket.flatMap FactorTable.scope).length :=
      fun f hf => by rw [List.length_flatMap]; exact List.le_sum_of_mem (List.mem_map_of_mem hf)
    rw [sumScopeLen_state, sumScopeLen_result hb hlen]
    obtain ⟨_, hfl_fr, _, hfl_res, _, _⟩ :=
      flattenScopes_spec (w := w) (args := ⟨d.bucketPtr, d.bucketLen, _⟩) hmem hb hlen rfl hscK
        (by dsimp only; fits)
  · rw [hfl_res, hfl_fr]
  · rw [hfl_fr]
    dsimp only
    fits

end Cslib.Algorithms.WordRAM.VariableElimination
