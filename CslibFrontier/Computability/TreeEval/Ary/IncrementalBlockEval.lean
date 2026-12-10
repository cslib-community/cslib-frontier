/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.TreeEval.Ary.IncrementalAddEval
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.EncodedTree

/-!
# Incremental `AddEval` on Williams's block-computation Tree Evaluation instance

Connects the minimal-stack, undo-free incremental Lagrange controller
(`Cslib.TreeEval.Ary.Incremental.incStep`) directly to the canonical three-window block-computation
Tree Evaluation instance `Turing.MultiTapePTM.BlockComputation.encodedTree` ([Williams2025],
arXiv v1, §3.2 and Appendix A).

Running `incStep` for `incSteps (k * 3 + 1) m q` steps from an arbitrary catalytic register bank
`S` recovers the exact leaving view and schedule validation (`actualSchedule` and
`(M.runFrom (Cfg.init M.q₀ input) (q * b)).{state, output}`) while keeping `stack.length ≤ q` at
every intermediate clock and restoring all `3 * k + 1` non-target registers verbatim, for both
1-bit multilinear extensions (`runInc_encodedTree_accepting_iff`) and packed chunk extensions
(`runInc_encodedTree_packed_accepting_iff`), as well as bit-exact binary catalytic tapes over
`GaloisField 2 k'` (`runBinaryCatalyticInc_encodedTree_eq`).

## Main definitions

* `Cslib.TreeEval.Ary.Incremental.decodeEmbed`: field-to-Boolean readout inverting `embed`.
* `Cslib.TreeEval.Ary.Incremental.invFinEmb`: computable left inverse for `Fin N ↪ K`.

## Main results

* `Cslib.TreeEval.Ary.Incremental.runInc_encodedTree_decode_eq`: exact decoded leaving-view
  recovery and verbatim non-target restoration for `incStep` on `encodedTree`.
* `Cslib.TreeEval.Ary.Incremental.runInc_encodedTree_accepting_iff`: exact deterministic
  multi-tape TM halting and acceptance recovery via `incStep` on `encodedTree`.
* `Cslib.TreeEval.Ary.Incremental.runInc_encodedTree_packed_accepting_iff`: packed-chunk version
  with `(k * 3 + 1) * r * (2 ^ w - 1) < m`.
* `Cslib.TreeEval.Ary.Incremental.runBinaryCatalyticInc_encodedTree_eq`: two-pass bit-exact
  binary-catalytic extraction over `GaloisField 2 k'` on `encodedTree`.
-/

public section

namespace Cslib.TreeEval.Ary.Incremental

open Turing Turing.MultiTapePTM Turing.MultiTapePTM.BlockComputation

section Readout

variable {K : Type*} [Field K] [DecidableEq K]

/-- Read back a bit vector from field values in `{0, 1}` by testing equality with `1`. -/
@[expose] def decodeEmbed {ℓ : ℕ} (x : Fin ℓ → K) : Fin ℓ → Bool :=
  fun i => decide (x i = 1)

/-- `decodeEmbed` is an exact left inverse of `Cslib.TreeEval.embed` over any field. -/
@[simp] theorem decodeEmbed_embed {ℓ : ℕ} (v : Fin ℓ → Bool) :
    decodeEmbed (embed (K := K) v) = v := by
  funext i
  cases hv : v i
  · simp only [decodeEmbed, embed, Cslib.BitString.bitVal, hv, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false_iff_not, zero_ne_one, not_false_eq_true]
  · simp only [decodeEmbed, embed, Cslib.BitString.bitVal, hv, ↓reduceIte, decide_true]

omit [Field K] in
/-- Computable left inverse of an injection `emb : Fin N ↪ K` (defaulting to `0` off-image). -/
@[expose] def invFinEmb {N : ℕ} (hN : 0 < N) (emb : Fin N ↪ K) (y : K) : Fin N :=
  match (List.finRange N).find? (fun a => decide (emb a = y)) with
  | some a => a
  | none => ⟨0, hN⟩

omit [Field K] in
/-- `invFinEmb` recovers every `a : Fin N` from `emb a`. -/
@[simp] theorem invFinEmb_apply {N : ℕ} (hN : 0 < N) (emb : Fin N ↪ K) (a : Fin N) :
    invFinEmb hN emb (emb a) = a := by
  unfold invFinEmb
  cases hfind : (List.finRange N).find? (fun b => decide (emb b = emb a)) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind a (List.mem_finRange a)
    simp only [decide_true, not_true_eq_false] at hnone
  | some b =>
    have hsome := List.find?_some hfind
    exact emb.injective (of_decide_eq_true hsome)

end Readout

section BlockTreeBridge

variable {K : Type*} [Field K] [DecidableEq K]
variable {k q s b m : ℕ} {State : Type} [NeZero b]

/-- **Exact leaving-view recovery and verbatim catalytic restoration on `encodedTree`.**
Running `incStep` for `incSteps (k * 3 + 1) m q` steps on the Williams block-computation tree
adds `embed (encodedTree ...).eval` into register `t₀`, restores all `3 * k + 1` other registers
verbatim, empties the stack with `returning = true`, and keeps `stack.length ≤ q` at every clock. -/
theorem runInc_encodedTree_decode_eq (M : MultiTapeTM k Bool State) (input : List Bool)
    (σ : Schedule k q) (e : State ≃ Fin s)
    (hD : (k * 3 + 1) * Encoding.width k s b < m)
    (z : Fin m ↪ K) (hz0 : z ⟨0, Nat.zero_lt_of_lt hD⟩ = 0) (hz1 : ∀ u, z u ≠ 1)
    (t₀ : Fin (k * 3 + 2)) (S : Ary.State K (k * 3 + 1) (Encoding.width k s b)) :
    let T := encodedTree (ofDeterministic M) input b σ e
    let stepFn := incStep (Nat.succ_pos _) (Nat.zero_lt_of_lt hD) z embed
      (fun f x i => MvPolynomial.eval (fun p => x p.1 p.2) (Ary.gatePoly f i)) T.nodeAt 1 t₀
    let qFinal := stepFn^[incSteps (k * 3 + 1) m q] ⟨S, [], false⟩
    Encoding.decode e (decodeEmbed (qFinal.regs t₀ - S t₀)) =
        value (ofDeterministic M) input b σ q ∧
      qFinal.stack = [] ∧ qFinal.returning = true ∧
      (∀ rIdx, rIdx ≠ t₀ → qFinal.regs rIdx = S rIdx) ∧
      (∀ n, (stepFn^[n] ⟨S, [], false⟩).stack.length ≤ q) := by
  dsimp only
  set T := encodedTree (ofDeterministic M) input b σ e
  have hrun := runInc_embed_eq (Nat.succ_pos (k * 3)) hD z hz0 hz1 T 1 t₀ S
  have hdiff : Function.update S t₀ (S t₀ + (1 : K) • embed T.eval) t₀ - S t₀ =
      embed (K := K) T.eval := by
    funext i
    simp only [Function.update_self, Pi.sub_apply, Pi.add_apply, one_smul, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrun, hdiff, decodeEmbed_embed]
    exact decode_eval_encodedTree (ofDeterministic M) input σ e
  · rw [hrun]
  · rw [hrun]
  · intro rIdx hr
    rw [hrun]
    exact Function.update_of_ne hr _ _
  · intro n
    exact stack_length_runInc_le (Nat.succ_pos (k * 3)) (Nat.zero_lt_of_lt hD) z embed _ T 1 t₀ S n

/-- **Exact deterministic multi-tape TM acceptance recovery via incremental `AddEval`.**
The decoded root extracted from `incStep` on `encodedTree (ofDeterministic M) input b σ e` accepts
iff `σ` is the actual block movement schedule and `M` halts with output `[true]` at step `q * b`. -/
theorem runInc_encodedTree_accepting_iff (M : MultiTapeTM k Bool State) (input : List Bool)
    (σ : Schedule k q) (e : State ≃ Fin s)
    (hD : (k * 3 + 1) * Encoding.width k s b < m)
    (z : Fin m ↪ K) (hz0 : z ⟨0, Nat.zero_lt_of_lt hD⟩ = 0) (hz1 : ∀ u, z u ≠ 1)
    (t₀ : Fin (k * 3 + 2)) (S : Ary.State K (k * 3 + 1) (Encoding.width k s b)) :
    let T := encodedTree (ofDeterministic M) input b σ e
    let qFinal := (incStep (Nat.succ_pos _) (Nat.zero_lt_of_lt hD) z embed
      (fun f x i => MvPolynomial.eval (fun p => x p.1 p.2) (Ary.gatePoly f i)) T.nodeAt 1
      t₀)^[incSteps (k * 3 + 1) m q] ⟨S, [], false⟩
    (Encoding.decode e (decodeEmbed (qFinal.regs t₀ - S t₀))).elim false acceptingView = true ↔
      actualSchedule (ofDeterministic M) input b (q := q) = σ ∧
        (M.runFrom (Cfg.init M.q₀ input) (q * b)).state = none ∧
        (M.runFrom (Cfg.init M.q₀ input) (q * b)).output = [true] := by
  dsimp only
  have hdec := (runInc_encodedTree_decode_eq M input σ e hD z hz0 hz1 t₀ S).1
  rw [hdec, ← decode_eval_encodedTree (ofDeterministic M) input σ e]
  exact accepting_eval_encodedTree_ofDeterministic_iff M input σ e

/-- **Packed-chunk incremental `AddEval` recovery on `encodedTree`.**
Packing `Encoding.width k s b ≤ r * w` bits into `r` chunks of width `w` (`2 ^ w`-ary alphabet)
reduces the register width to `r` field elements with degree bound
`(k * 3 + 1) * r * (2 ^ w - 1) < m`, recovering exact TM halting/acceptance and restoring all
non-target registers verbatim. -/
theorem runInc_encodedTree_packed_accepting_iff {r w : ℕ}
    (M : MultiTapeTM k Bool State) (input : List Bool) (σ : Schedule k q) (e : State ≃ Fin s)
    (hw : Encoding.width k s b ≤ r * w) (hm : 0 < m)
    (hD : (k * 3 + 1) * r * (2 ^ w - 1) < m)
    (z : Fin m ↪ K) (hz0 : z ⟨0, hm⟩ = 0) (hz1 : ∀ u, z u ≠ 1)
    (emb : Fin (2 ^ w) ↪ K) (t₀ : Fin (k * 3 + 2)) (S : Ary.State K (k * 3 + 1) r) :
    let T := encodedTree (ofDeterministic M) input b σ e
    let encode := Ary.Packed.packBits hw
    let decode := Ary.Packed.unpackBits hw
    let qFinal := (incStep (Nat.succ_pos _) hm z (fun v i => emb (encode v i))
      (Ary.Packed.gateExtension emb encode decode) T.nodeAt 1 t₀)^[incSteps (k * 3 + 1) m q]
      ⟨S, [], false⟩
    let recovered := decode (fun i => invFinEmb (Nat.two_pow_pos w) emb (qFinal.regs t₀ i - S t₀ i))
    ((Encoding.decode e recovered).elim false acceptingView = true ↔
      actualSchedule (ofDeterministic M) input b (q := q) = σ ∧
        (M.runFrom (Cfg.init M.q₀ input) (q * b)).state = none ∧
        (M.runFrom (Cfg.init M.q₀ input) (q * b)).output = [true]) ∧
      qFinal.stack = [] ∧ qFinal.returning = true ∧
      (∀ rIdx, rIdx ≠ t₀ → qFinal.regs rIdx = S rIdx) := by
  dsimp only
  set T := encodedTree (ofDeterministic M) input b σ e
  have hD' : (k * 3 + 1) * r * (Fintype.card (Fin (2 ^ w)) - 1) < m := by
    simpa only [Fintype.card_fin] using hD
  have hrun := runInc_gateExtension_eq (Nat.succ_pos (k * 3)) hm z hz0 hz1 emb
    (Ary.Packed.packBits hw) (Ary.Packed.unpackBits hw) (Ary.Packed.unpackBits_packBits hw)
    hD' T 1 t₀ S
  have hrec : Ary.Packed.unpackBits hw (fun i => invFinEmb (Nat.two_pow_pos w) emb
      (Function.update S t₀ (S t₀ + (1 : K) • fun i => emb (Ary.Packed.packBits hw T.eval i))
        t₀ i - S t₀ i)) = T.eval := by
    have hpt (i : Fin r) : invFinEmb (Nat.two_pow_pos w) emb
        (Function.update S t₀ (S t₀ + (1 : K) • fun j => emb (Ary.Packed.packBits hw T.eval j))
          t₀ i - S t₀ i) = Ary.Packed.packBits hw T.eval i := by
      simp only [Function.update_self, Pi.add_apply, one_smul, add_sub_cancel_left,
        invFinEmb_apply]
    simp only [hpt, Ary.Packed.unpackBits_packBits]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun, hrec]
    exact accepting_eval_encodedTree_ofDeterministic_iff M input σ e
  · rw [hrun]
  · rw [hrun]
  · intro rIdx hr
    rw [hrun]
    exact Function.update_of_ne hr _ _

/-- **Two-pass binary-catalytic extraction on `encodedTree` over `GaloisField 2 k'`.**
For any `0 < k'` and `0 < m ≤ 2 ^ k' - 1` exceeding `(k * 3 + 1) * r * (2 ^ w - 1)`, the two-pass
incremental catalytic evaluator restores the raw binary catalytic tape `buf.catTape` bit-for-bit
while adding the packed chunk `emb (packBits hw T.eval coord)` to `buf.cleanAcc`. -/
theorem runBinaryCatalyticInc_encodedTree_eq {r w k' : ℕ}
    (M : MultiTapeTM k Bool State) (input : List Bool) (σ : Schedule k q) (e : State ≃ Fin s)
    (hw : Encoding.width k s b ≤ r * w) (hk' : 0 < k') (hm : 0 < m)
    (hle : m ≤ 2 ^ k' - 1) (hD : (k * 3 + 1) * r * (2 ^ w - 1) < m)
    (emb : Fin (2 ^ w) ↪ GaloisField 2 k') (t₀ : Fin (k * 3 + 2)) (coord : Fin r)
    (buf : BinaryCatalyticBuf (k * 3 + 1) r k') :
    let T := encodedTree (ofDeterministic M) input b σ e
    let bitEquiv := galoisFieldBitsEquiv k' hk'
    let z := galoisFieldIncNodes hk' hm hle
    runBinaryCatalyticIncCoord (Nat.succ_pos _) hm bitEquiv z emb
        (Ary.Packed.packBits hw) (Ary.Packed.unpackBits hw) T t₀ coord buf =
      ⟨buf.catTape,
        bitEquiv (bitEquiv.symm buf.cleanAcc + emb (Ary.Packed.packBits hw T.eval coord))⟩ := by
  have hD' : (k * 3 + 1) * r * (Fintype.card (Fin (2 ^ w)) - 1) < m := by
    simpa only [Fintype.card_fin] using hD
  exact runBinaryCatalyticIncCoord_eq (Nat.succ_pos _) hm (galoisFieldBitsEquiv k' hk')
    (galoisFieldIncNodes hk' hm hle) (galoisFieldIncNodes_zero hk' hm hle)
    (galoisFieldIncNodes_ne_one hk' hm hle) emb (Ary.Packed.packBits hw)
    (Ary.Packed.unpackBits hw) (Ary.Packed.unpackBits_packBits hw) hD' _ t₀ coord buf

end BlockTreeBridge

end Cslib.TreeEval.Ary.Incremental
