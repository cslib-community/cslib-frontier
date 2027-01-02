/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme
public import CslibFrontier.Crypto.Protocols.Commitment.IdealPerm.Collision
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete `vole-mole-rs` `KP800` Layouts, Spend Circuit, `ACT.Scheme`, and `IdealPerm` Bridges

This module formalizes the concrete `Keccak-p[800, 12]` (`KP800`, [NISTFIPS202]) state layouts,
domain separation, collision-injectivity bridges, `65`-bit ripple-carry + `s7` (`4 + 3 + 5`)
meet-in-the-middle spend circuit, proof-free salted `ACT.Scheme` instantiation, and bidirectional
ideal-permutation bounds for `VOLE-ACT` matching `vole-mole-rs` commit `653e0e88` (building on
[VOLEACT2026], [VoleMole2026], and [Katz2026MOLE], tracked in `#24661`).

## Key wire-level alignment with `vole-mole-rs` (`653e0e88`)

* **Squeezed `(c, nf) = Com(t, r)` without `ctx_cred`**: `voleAct653ComState` packs `t` (`8` B LE
  at `0..8`), `r` (`24` B at `8..32`), `64` zero bytes (`32..96`), and `COM_DST = [2, 0, 0, 1]`
  (`96..100`), with `|voleAct653ComValidSet| = 2^256`. Applying `π` squeezes `c = out[0..32]` and
  `nf = out[32..56]` (`44` B hidden capacity; `68` B hidden tail for `c` alone; `76` B hidden tail
  for `nf` alone).
* **Proof-free salted `Tag(c, x, salt, ctx_cred, is_init)`**: `voleAct653TagState` packs `c`
  (`32` B at `0..32`), `x` (`8` B LE at `32..40`), `salt` (`16` B at `40..56`), `ctx_cred` (`32` B
  at `56..88`), `is_init` (`1` B at `88..89`), `7` zero bytes (`89..96`), and
  `TAG_DST = [2, 0, 0, 2]` (`96..100`). Globally `|voleAct653TagValidSet| = 2^705`; for fixed
  public `ctx_cred`, `|voleAct653TagValidSetForCtx ctx| = 2^449` (matching
  `init_state_with_fixed::<89, 32>`), leaving `351` fixed bits against inverse permutation queries.
* **Three `KP800` calls and `65`-bit ripple-carry balance check**: `VoleAct653SpendCircuit` wires
  `Com(t, r)`, `Tag(c, x, salt, ctx_cred, is_init)`, and `Com(t_next, r_next)` via `s7` MitM
  residuals together with the `65`-bit ripple-carry equality `t + x = t_next + d` in `ℕ` and the
  quadratic `is_init * t_j = 0` guard (`voleAct653SpendCircuit_iff`).
* **Bidirectional `IdealPerm` bounds**: specializes `IdealPerm.permComHiding_advantage_le`,
  `IdealPerm.permComCollision_succProbability_le`, `IdealPerm.permCollision_succProbability_le`,
  and `IdealPerm.permComTargetPreimage_succProbability_le` to both the `vole-mole-rs` (`653e0e88`)
  layouts and the sibling `VoleAct.Scheme` (`actComValidSet` / `actTagValidSet`) layouts.

## Scope

* All `IdealPerm` bounds are classical query-bounded information-theoretic bounds in `ℝ`/`ℝ≥0`
  under explicit denominator guards (`Q_fwd + Q_inv + 2 < 2 ^ 800`); concrete `Keccak-p[800, 12]`
  cryptanalysis, QROM bounds, and Word-RAM runtime certificates are out of scope.
* In `VoleAct653SpendCircuit`, wires live in `ZMod 2` and `sig.verify` is left abstract.

## Main definitions

* `voleAct653DstCom`, `voleAct653DstTag`, `VoleAct653ComInput`, `voleAct653ComState`,
  `voleAct653ComValidSet`, `VoleAct653TagInput`, `voleAct653TagState`, `voleAct653TagValidSet`,
  `voleAct653TagValidSetForCtx`: `100`-byte `KP800` input encodings and valid state sets.
* `voleAct653NfSplitEquiv`, `voleAct653Com`, `voleAct653Nf`, `voleAct653Tag`,
  `voleAct653ComPermSpec`: output splits, evaluators, and `PermCommitmentSpec`.
* `rippleCarryConstraints`, `rippleSumBit`, `rippleBalance65Constraints`, `encodeRippleCarries`:
  exact `65`-bit ripple-carry balance constraints matching `src/act/spend.rs`.
* `VoleAct653SpendStmt`, `VoleAct653SpendWit`, `VoleAct653SpendRel`, `VoleAct653SpendAux`,
  `VoleAct653SpendCircuit`: spend relation and `3`-`KP800` `s7` MitM spend circuit.
* `VoleAct653PendingToken`, `VoleAct653Token`, `VoleAct653PendingSpend`,
  `VoleAct653IssueResponse`, `VoleAct653SpendResponse`, `voleAct653Types`, `voleAct653Scheme`:
  concrete `ACT.Scheme` instantiation with proof-free salted issuance and squeezed `(c, nf)`.

## Main results

* `voleAct653ComState_injective`, `voleAct653TagState_injective`,
  `voleAct653TagState_init_ne_change`, `voleAct653ComState_ne_voleAct653TagState`,
  `disjoint_voleAct653ComValidSet_voleAct653TagValidSet`: injectivity and domain separation.
* `card_voleAct653ComValidSet`, `card_voleAct653TagValidSet`,
  `card_voleAct653TagValidSetForCtx`: exact valid-set cardinalities (`2^256`, `2^705`, `2^449`).
* `voleAct653Com_inj_of_noCollision`, `voleAct653Tag_inj_of_noCollision`: collision-injectivity
  bridges on `u64`-bounded balances and deltas.
* `rippleBalance65Constraints_iff`, `voleAct653SpendCircuit_iff`, `voleAct653Scheme_correct`:
  exact `65`-bit ripple-carry equivalence, spend-circuit equivalence, and multi-round correctness.
* `voleAct653Com_idealPerm_hiding_le`, `voleAct653Com_idealPerm_collision_le`,
  `voleAct653Nf_idealPerm_collision_le`, `voleAct653TagForCtx_idealPerm_collision_le`,
  `voleAct653TagForCtx_idealPerm_targetPreimage_le`, `schemeActCom_idealPerm_collision_le`,
  `schemeActTag4_idealPerm_collision_le`: bidirectional `IdealPerm` bounds.

## References

* [NIST, *SHA-3 Standard*, FIPS PUB 202][NISTFIPS202], Section 3.1.2.
* [T. Zhang, C. Patton, and S. Schlesinger, *VOLE-ACT*][VOLEACT2026].
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026].
* [J. Katz, *Security Definitions and Proofs for MOLE*][Katz2026MOLE].
-/

public section

open scoped NNReal

namespace Cslib.Crypto.AnonymousToken.VoleAct

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp Cslib.RandomPermutation
open Cslib.Crypto.Protocols.Commitment.IdealPerm
open Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange

/-! ### Exact `vole-mole-rs` (`653e0e88`) `KP800` input layouts and domain separation -/

/-- `4`-byte `VOLE-ACT` commitment DST `[2, 0, 0, 1]` placed at bytes `96..100` (`src/dst.rs`). -/
@[expose] def voleAct653DstCom : List Byte := [0x02, 0x00, 0x00, 0x01]

/-- `4`-byte `VOLE-ACT` tag DST `[2, 0, 0, 2]` placed at bytes `96..100` (`src/dst.rs`). -/
@[expose] def voleAct653DstTag : List Byte := [0x02, 0x00, 0x00, 0x02]

/-- Semantic `256`-bit (`32`-byte) input `(t, r)` to `vole-mole-rs` (`653e0e88`) `Com(t, r)`.
Note that `ctx_cred` is intentionally omitted from `Com` and bound only in `Tag`. -/
structure VoleAct653ComInput where
  /-- `8`-byte little-endian committed credit `t`. -/
  t : FixedBytes 8
  /-- `24`-byte secret commitment opening `r` (`r[0..16]` is the CRT witness prefix). -/
  r : FixedBytes 24
  deriving DecidableEq, Inhabited

instance : Fintype VoleAct653ComInput :=
  Fintype.ofEquiv (FixedBytes 8 × FixedBytes 24)
    ⟨fun ⟨t, r⟩ => ⟨t, r⟩, fun a => (a.t, a.r), fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `Com(t, r)` state (`t[0..8] || r[8..32] || 0^64 || [2, 0, 0, 1]`). -/
@[expose] def voleAct653ComState (inp : VoleAct653ComInput) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (inp.t.toList ++ inp.r.toList ++ List.replicate 64 0 ++ voleAct653DstCom)
    (by simp only [voleAct653DstCom, FixedBytes.length_toList, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil])

/-- Semantic `705`-bit input `(c, x, salt, ctx_cred, is_init)` to `vole-mole-rs` (`653e0e88`)
salted proof-free `Tag`. -/
structure VoleAct653TagInput where
  /-- `32`-byte credential commitment `c`. -/
  c : FixedBytes 32
  /-- `8`-byte little-endian initial balance or refund `x`. -/
  x : FixedBytes 8
  /-- `16`-byte fresh signing salt. -/
  salt : FixedBytes 16
  /-- `32`-byte credential context `ctx_cred`. -/
  ctxCred : FixedBytes 32
  /-- `1`-bit issuance flag (`true` at issuance, `false` for change credentials). -/
  isInit : Bool
  deriving DecidableEq, Inhabited

instance : Fintype VoleAct653TagInput :=
  Fintype.ofEquiv (FixedBytes 32 × FixedBytes 8 × FixedBytes 16 × FixedBytes 32 × Bool)
    ⟨fun ⟨c, x, s, ctx, b⟩ => ⟨c, x, s, ctx, b⟩,
      fun a => (a.c, a.x, a.salt, a.ctxCred, a.isInit), fun _ => rfl, fun _ => rfl⟩

/-- Exact `100`-byte `Tag(c, x, salt, ctx_cred, is_init)` state:
`c[0..32] || x[32..40] || salt[40..56] || ctx_cred[56..88] || is_init[88] || 0^7 || [2, 0, 0, 2]`.
-/
@[expose] def voleAct653TagState (inp : VoleAct653TagInput) : FixedBytes 100 :=
  FixedBytes.ofListExact
    (inp.c.toList ++ inp.x.toList ++ inp.salt.toList ++ inp.ctxCred.toList ++
      [if inp.isInit then (1 : Byte) else 0] ++ List.replicate 7 0 ++ voleAct653DstTag)
    (by simp only [voleAct653DstTag, FixedBytes.length_toList, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil])

private lemma byte_of_toList_eq {s : FixedBytes 100} {xs : List Byte} (h : s.toList = xs)
    {i : ℕ} (hi : i < 100) :
    s ⟨i, hi⟩ = xs[i]'(h ▸ (FixedBytes.length_toList s).symm ▸ hi) := by
  subst h
  simp only [FixedBytes.toList, List.getElem_ofFn]

private lemma toList_len_eq {m : ℕ} (x y : FixedBytes m) : x.toList.length = y.toList.length :=
  (FixedBytes.length_toList x).trans (FixedBytes.length_toList y).symm

private lemma card_range_toFinset {α γ : Type*} [Fintype α] {f : α → γ}
    (hf : Function.Injective f) : (Set.finite_range f).toFinset.card = Fintype.card α := by
  have heq : (Set.finite_range f).toFinset = Finset.univ.map ⟨f, hf⟩ := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
  rw [heq, Finset.card_map, Finset.card_univ]

private lemma card_fb (n k : ℕ) (h : 8 * n = k) : Fintype.card (FixedBytes n) = 2 ^ k := by
  rw [FixedBytes.card, h]

/-- Byte `99` of `voleAct653ComState` is `0x01` (purpose byte of `COM_DST`). -/
@[simp, scoped grind =] theorem voleAct653ComState_byte99 (inp : VoleAct653ComInput) :
    voleAct653ComState inp ⟨99, by decide⟩ = 0x01 := by
  let pre := inp.t.toList ++ inp.r.toList ++ List.replicate 64 (0 : Byte)
  have hpre : pre.length = 96 := by
    simp only [pre, FixedBytes.length_toList, List.length_append, List.length_replicate]
  have hlist : (voleAct653ComState inp).toList = pre ++ voleAct653DstCom := by
    simp only [voleAct653ComState, FixedBytes.toList_ofListExact, pre]
  rw [byte_of_toList_eq hlist (by decide), List.getElem_append_right (by omega)]
  simp only [hpre, voleAct653DstCom]
  rfl

/-- Byte `99` of `voleAct653TagState` is `0x02` (purpose byte of `TAG_DST`). -/
@[simp, scoped grind =] theorem voleAct653TagState_byte99 (inp : VoleAct653TagInput) :
    voleAct653TagState inp ⟨99, by decide⟩ = 0x02 := by
  let pre := inp.c.toList ++ inp.x.toList ++ inp.salt.toList ++ inp.ctxCred.toList ++
    [if inp.isInit then (1 : Byte) else 0] ++ List.replicate 7 (0 : Byte)
  have hpre : pre.length = 96 := by
    simp only [pre, FixedBytes.length_toList, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
  have hlist : (voleAct653TagState inp).toList = pre ++ voleAct653DstTag := by
    simp only [voleAct653TagState, FixedBytes.toList_ofListExact, pre]
  rw [byte_of_toList_eq hlist (by decide), List.getElem_append_right (by omega)]
  simp only [hpre, voleAct653DstTag]
  rfl

/-- Byte `88` of `voleAct653TagState` encodes `if inp.isInit then 1 else 0`. -/
@[simp, scoped grind =] theorem voleAct653TagState_byte88 (inp : VoleAct653TagInput) :
    voleAct653TagState inp ⟨88, by decide⟩ = if inp.isInit then 1 else 0 := by
  let pre := inp.c.toList ++ inp.x.toList ++ inp.salt.toList ++ inp.ctxCred.toList
  have hpre : pre.length = 88 := by
    simp only [pre, FixedBytes.length_toList, List.length_append]
  have hlist : (voleAct653TagState inp).toList =
      pre ++ ((if inp.isInit then (1 : Byte) else 0) ::
        (List.replicate 7 0 ++ voleAct653DstTag)) := by
    rw [voleAct653TagState, FixedBytes.toList_ofListExact]
    simp only [pre, List.append_assoc, List.cons_append, List.nil_append]
  rw [byte_of_toList_eq hlist (by decide), List.getElem_append_right (by omega)]
  simp only [hpre, Nat.sub_self, List.getElem_cons_zero]

/-- Bit `704 = 8 * 88` of `voleAct653TagState` equals `inp.isInit`; bits `705..711` are `false`. -/
theorem voleAct653TagState_initBit (inp : VoleAct653TagInput) :
    stateBit (voleAct653TagState inp) ⟨704, by decide⟩ = inp.isInit ∧
    ∀ b : Fin 7, stateBit (voleAct653TagState inp) ⟨705 + b.val, by omega⟩ = false := by
  refine ⟨?_, fun b => ?_⟩
  · change (voleAct653TagState inp ⟨88, by decide⟩).val.testBit 0 = inp.isInit
    rw [voleAct653TagState_byte88]
    cases inp.isInit <;> decide
  · simp only [stateBit, show (705 + b.val) / 8 = 88 by omega,
      show (705 + b.val) % 8 = b.val + 1 by omega, voleAct653TagState_byte88]
    cases inp.isInit <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one,
      Nat.testBit_succ, show (1 : ℕ) / 2 = 0 from rfl, Nat.zero_testBit]

/-- `voleAct653ComState` is injective on `(t, r)`. -/
theorem voleAct653ComState_injective : Function.Injective voleAct653ComState := by
  rintro ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ h
  have hlist := congrArg FixedBytes.toList h
  simp only [voleAct653ComState, FixedBytes.toList_ofListExact, List.append_assoc] at hlist
  obtain ⟨ht, hlist⟩ := List.append_inj hlist (toList_len_eq t₁ t₂)
  obtain ⟨hr, _⟩ := List.append_inj hlist (toList_len_eq r₁ r₂)
  exact congrArg₂ VoleAct653ComInput.mk (List.ofFn_injective ht) (List.ofFn_injective hr)

/-- `voleAct653TagState` is injective on `(c, x, salt, ctxCred, isInit)`. -/
theorem voleAct653TagState_injective : Function.Injective voleAct653TagState := by
  rintro ⟨c₁, x₁, s₁, ctx₁, b₁⟩ ⟨c₂, x₂, s₂, ctx₂, b₂⟩ h
  have hlist := congrArg FixedBytes.toList h
  simp only [voleAct653TagState, FixedBytes.toList_ofListExact, List.append_assoc] at hlist
  obtain ⟨hc, hlist⟩ := List.append_inj hlist (toList_len_eq c₁ c₂)
  obtain ⟨hx, hlist⟩ := List.append_inj hlist (toList_len_eq x₁ x₂)
  obtain ⟨hs, hlist⟩ := List.append_inj hlist (toList_len_eq s₁ s₂)
  obtain ⟨hctx, hlist⟩ := List.append_inj hlist (toList_len_eq ctx₁ ctx₂)
  obtain ⟨rfl, rfl, rfl, rfl⟩ : c₁ = c₂ ∧ x₁ = x₂ ∧ s₁ = s₂ ∧ ctx₁ = ctx₂ :=
    ⟨List.ofFn_injective hc, List.ofFn_injective hx, List.ofFn_injective hs,
      List.ofFn_injective hctx⟩
  have hflag : (if b₁ then (1 : Byte) else 0) = if b₂ then 1 else 0 := (List.cons.inj hlist).1
  cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hflag (by decide)

/-- Initial (`isInit = true`) and change (`isInit = false`) tag states differ at byte `88`. -/
theorem voleAct653TagState_init_ne_change (c₁ c₂ : FixedBytes 32) (x₁ x₂ : FixedBytes 8)
    (s₁ s₂ : FixedBytes 16) (ctx₁ ctx₂ : FixedBytes 32) :
    voleAct653TagState ⟨c₁, x₁, s₁, ctx₁, true⟩ ≠ voleAct653TagState ⟨c₂, x₂, s₂, ctx₂, false⟩ :=
  fun h => absurd (show (1 : Byte) = 0 from
    (voleAct653TagState_byte88 _).symm.trans
      ((congrFun h ⟨88, by decide⟩).trans (voleAct653TagState_byte88 _))) (by decide)

/-- Every `Com` state differs from every `Tag` state at byte `99` (`0x01 ≠ 0x02`). -/
theorem voleAct653ComState_ne_voleAct653TagState (ci : VoleAct653ComInput)
    (ti : VoleAct653TagInput) :
    voleAct653ComState ci ≠ voleAct653TagState ti :=
  fun h => absurd ((voleAct653ComState_byte99 ci).symm.trans
    ((congrFun h ⟨99, by decide⟩).trans (voleAct653TagState_byte99 ti))) (by decide)

/-- Valid `100`-byte `Com(t, r)` input states (`|voleAct653ComValidSet| = 2^256`). -/
noncomputable def voleAct653ComValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range voleAct653ComState).toFinset

/-- Membership characterization for `voleAct653ComValidSet`. -/
@[simp, scoped grind =] theorem mem_voleAct653ComValidSet {s : FixedBytes 100} :
    s ∈ voleAct653ComValidSet ↔ ∃ inp, voleAct653ComState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact cardinality `2^256` (`256` variable / `544` fixed bits) of `voleAct653ComValidSet`. -/
theorem card_voleAct653ComValidSet : voleAct653ComValidSet.card = 2 ^ 256 := by
  rw [voleAct653ComValidSet, card_range_toFinset voleAct653ComState_injective, Fintype.ofEquiv_card,
    Fintype.card_prod, card_fb 8 64 rfl, card_fb 24 192 rfl, ← pow_add]

/-- Valid `100`-byte `Tag` input states across all `ctx_cred`
(`|voleAct653TagValidSet| = 2^705`). -/
noncomputable def voleAct653TagValidSet : Finset (FixedBytes 100) :=
  (Set.finite_range voleAct653TagState).toFinset

/-- Membership characterization for `voleAct653TagValidSet`. -/
@[simp, scoped grind =] theorem mem_voleAct653TagValidSet {s : FixedBytes 100} :
    s ∈ voleAct653TagValidSet ↔ ∃ inp, voleAct653TagState inp = s :=
  (Set.Finite.mem_toFinset _).trans Set.mem_range

/-- Exact global cardinality `2^705` of `voleAct653TagValidSet`. -/
theorem card_voleAct653TagValidSet : voleAct653TagValidSet.card = 2 ^ 705 := by
  rw [voleAct653TagValidSet, card_range_toFinset voleAct653TagState_injective, Fintype.ofEquiv_card,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    card_fb 32 256 rfl, card_fb 8 64 rfl, card_fb 16 128 rfl, Fintype.card_bool,
    ← pow_succ, ← pow_add, ← pow_add, ← pow_add]

/-- Valid `100`-byte `Tag` input states for a fixed public `ctx_cred`
(`|voleAct653TagValidSetForCtx ctx| = 2^449`, matching `init_state_with_fixed::<89, 32>`). -/
noncomputable def voleAct653TagValidSetForCtx (ctx : FixedBytes 32) : Finset (FixedBytes 100) :=
  (Set.finite_range fun p : FixedBytes 32 × FixedBytes 8 × FixedBytes 16 × Bool =>
    voleAct653TagState ⟨p.1, p.2.1, p.2.2.1, ctx, p.2.2.2⟩).toFinset

/-- Membership characterization for `voleAct653TagValidSetForCtx`. -/
@[simp, scoped grind =] theorem mem_voleAct653TagValidSetForCtx {ctx : FixedBytes 32}
    {s : FixedBytes 100} :
    s ∈ voleAct653TagValidSetForCtx ctx ↔
      ∃ c x salt b, voleAct653TagState ⟨c, x, salt, ctx, b⟩ = s := by
  rw [voleAct653TagValidSetForCtx, Set.Finite.mem_toFinset, Set.mem_range]
  exact ⟨fun ⟨⟨c, x, salt, b⟩, h⟩ => ⟨c, x, salt, b, h⟩,
    fun ⟨c, x, salt, b, h⟩ => ⟨⟨c, x, salt, b⟩, h⟩⟩

/-- Exact fixed-context cardinality `2^449` (`449` variable / `351` fixed bits) of
`voleAct653TagValidSetForCtx ctx`. -/
theorem card_voleAct653TagValidSetForCtx (ctx : FixedBytes 32) :
    (voleAct653TagValidSetForCtx ctx).card = 2 ^ 449 := by
  have hinj : Function.Injective (fun p : FixedBytes 32 × FixedBytes 8 × FixedBytes 16 × Bool =>
      voleAct653TagState ⟨p.1, p.2.1, p.2.2.1, ctx, p.2.2.2⟩) := by
    rintro ⟨c₁, x₁, s₁, b₁⟩ ⟨c₂, x₂, s₂, b₂⟩ h
    obtain ⟨rfl, rfl, rfl, _, rfl⟩ := VoleAct653TagInput.mk.inj (voleAct653TagState_injective h)
    rfl
  rw [voleAct653TagValidSetForCtx, card_range_toFinset hinj, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, card_fb 32 256 rfl, card_fb 8 64 rfl, card_fb 16 128 rfl, Fintype.card_bool,
    ← pow_succ, ← pow_add, ← pow_add]

/-- `voleAct653ComValidSet` and `voleAct653TagValidSet` are disjoint inside `FixedBytes 100`. -/
theorem disjoint_voleAct653ComValidSet_voleAct653TagValidSet :
    Disjoint voleAct653ComValidSet voleAct653TagValidSet := by
  refine Finset.disjoint_left.mpr fun s hs ht => ?_
  obtain ⟨ci, rfl⟩ := mem_voleAct653ComValidSet.mp hs
  obtain ⟨ti, hti⟩ := mem_voleAct653TagValidSet.mp ht
  exact voleAct653ComState_ne_voleAct653TagState ci ti hti.symm

/-! ### Squeezed `(c, nf)` output split, evaluators, and collision-injectivity bridges -/

/-- Equivalence extracting the squeezed `24`-byte nullifier at bytes `32..56` together with the
complementary `76`-byte tail (`[0..32)` followed by `[56..100)`). -/
@[expose] def voleAct653NfSplitEquiv : FixedBytes 100 ≃ FixedBytes 24 × FixedBytes 76 where
  toFun s :=
    (fun i => s ⟨32 + i.val, by omega⟩,
     fun j => if h : j.val < 32 then s ⟨j.val, by omega⟩ else s ⟨j.val + 24, by omega⟩)
  invFun p k :=
    if h1 : k.val < 32 then p.2 ⟨k.val, by omega⟩
    else if h2 : k.val < 56 then p.1 ⟨k.val - 32, by omega⟩
    else p.2 ⟨k.val - 24, by omega⟩
  left_inv s := by
    funext k
    dsimp only
    split_ifs <;> first | rfl | exact congrArg s (Fin.ext (by dsimp only; omega))
  right_inv p := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · dsimp only
      split_ifs <;> first | exact congrArg p.1 (Fin.ext (by dsimp only; omega)) | omega
    · dsimp only
      split_ifs <;> first | rfl | exact congrArg p.2 (Fin.ext (by dsimp only; omega)) | omega

/-- First projection of `voleAct653NfSplitEquiv` reads bytes `32..56`. -/
@[simp, scoped grind =] theorem voleAct653NfSplitEquiv_fst (s : FixedBytes 100) (i : Fin 24) :
    (voleAct653NfSplitEquiv s).1 i = s ⟨32 + i.val, by omega⟩ := rfl

/-- Squeezed `32`-byte commitment `c = π(com_state(t, r))[0..32]`. -/
@[expose] def voleAct653Com (π : Equiv.Perm (FixedBytes 100)) (t : ℕ) (r : FixedBytes 24) :
    FixedBytes 32 :=
  (kp800StateSplitEquiv (π (voleAct653ComState ⟨natToFixedBytesLE 8 t, r⟩))).1

/-- Squeezed `24`-byte nullifier `nf = π(com_state(t, r))[32..56]`. -/
@[expose] def voleAct653Nf (π : Equiv.Perm (FixedBytes 100)) (t : ℕ) (r : FixedBytes 24) :
    FixedBytes 24 :=
  (voleAct653NfSplitEquiv (π (voleAct653ComState ⟨natToFixedBytesLE 8 t, r⟩))).1

/-- Salted proof-free `45`-byte UOV target `Tag(c, x, salt, ctx_cred, is_init)`. -/
@[expose] def voleAct653Tag (π : Equiv.Perm (FixedBytes 100)) (c : FixedBytes 32) (x : ℕ)
    (salt : FixedBytes 16) (ctxCred : FixedBytes 32) (isInit : Bool) : FixedBytes 45 :=
  (uovTargetOutputEquiv (π (voleAct653TagState
    ⟨c, natToFixedBytesLE 8 x, salt, ctxCred, isInit⟩))).1

private lemma u64Max_lt_pow64 : u64Max < 2 ^ (8 * 8) := by
  rw [show 8 * 8 = 64 from rfl]
  exact Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos

/-- Collision-injectivity bridge for `voleAct653Com`: when `π` has no `32`-byte commitment
collision on `voleAct653ComValidSet`, equal commitments on `u64`-bounded `(t₁, r₁)` and `(t₂, r₂)`
force `(t₁, r₁) = (t₂, r₂)` (and therefore equal squeezed nullifiers). -/
theorem voleAct653Com_inj_of_noCollision {π : Equiv.Perm (FixedBytes 100)}
    (hNoColl : ∀ s₁ ∈ voleAct653ComValidSet, ∀ s₂ ∈ voleAct653ComValidSet,
      (kp800StateSplitEquiv (π s₁)).1 = (kp800StateSplitEquiv (π s₂)).1 → s₁ = s₂)
    {t₁ t₂ : ℕ} {r₁ r₂ : FixedBytes 24} (ht₁ : t₁ ≤ u64Max) (ht₂ : t₂ ≤ u64Max)
    (heq : voleAct653Com π t₁ r₁ = voleAct653Com π t₂ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  have hs := hNoColl _ (mem_voleAct653ComValidSet.mpr ⟨_, rfl⟩)
    _ (mem_voleAct653ComValidSet.mpr ⟨_, rfl⟩) heq
  obtain ⟨htb, hr⟩ := VoleAct653ComInput.mk.inj (voleAct653ComState_injective hs)
  exact ⟨natToFixedBytesLE_injOn 8 (Nat.lt_of_le_of_lt ht₁ u64Max_lt_pow64)
    (Nat.lt_of_le_of_lt ht₂ u64Max_lt_pow64) htb, hr⟩

/-- Collision-injectivity bridge for `voleAct653Tag`: when `π` has no `45`-byte target collision on
`voleAct653TagValidSet`, equal tags on `u64`-bounded deltas force equality of all five inputs
`(c, x, salt, ctxCred, isInit)`. -/
theorem voleAct653Tag_inj_of_noCollision {π : Equiv.Perm (FixedBytes 100)}
    (hNoColl : ∀ s₁ ∈ voleAct653TagValidSet, ∀ s₂ ∈ voleAct653TagValidSet,
      (uovTargetOutputEquiv (π s₁)).1 = (uovTargetOutputEquiv (π s₂)).1 → s₁ = s₂)
    {c₁ c₂ : FixedBytes 32} {x₁ x₂ : ℕ} {s₁ s₂ : FixedBytes 16}
    {ctx₁ ctx₂ : FixedBytes 32} {b₁ b₂ : Bool}
    (hx₁ : x₁ ≤ u64Max) (hx₂ : x₂ ≤ u64Max)
    (heq : voleAct653Tag π c₁ x₁ s₁ ctx₁ b₁ = voleAct653Tag π c₂ x₂ s₂ ctx₂ b₂) :
    c₁ = c₂ ∧ x₁ = x₂ ∧ s₁ = s₂ ∧ ctx₁ = ctx₂ ∧ b₁ = b₂ := by
  have hs := hNoColl _ (mem_voleAct653TagValidSet.mpr ⟨_, rfl⟩)
    _ (mem_voleAct653TagValidSet.mpr ⟨_, rfl⟩) heq
  obtain ⟨hc, hxb, hsEq, hctx, hb⟩ := VoleAct653TagInput.mk.inj (voleAct653TagState_injective hs)
  exact ⟨hc, natToFixedBytesLE_injOn 8 (Nat.lt_of_le_of_lt hx₁ u64Max_lt_pow64)
    (Nat.lt_of_le_of_lt hx₂ u64Max_lt_pow64) hxb, hsEq, hctx, hb⟩

/-! ### Exact `65`-bit ripple-carry balance circuit and `3`-`KP800` spend circuit -/

/-- Quadratic ripple-carry constraints for `a + b` over `64` bits (`src/act/spend.rs:60-83`):
carry bit `k i` (`k_{i+1}`) equals `maj(a i, b i, k_{i})` with `k_0 = 0`. -/
@[expose] def rippleCarryConstraints (a b k : Fin 64 → ZMod 2) : Prop :=
  ∀ i : Fin 64,
    let kPrev : ZMod 2 := if h : i.val = 0 then 0 else k ⟨i.val - 1, by omega⟩
    k i = a i * b i + (a i + b i) * kPrev

/-- `65`-bit ripple-adder sum output for `a + b` with witness carries `k`
(`sum[i] = a[i] + b[i] + k_{i}` for `i < 64`, `sum[64] = k[63]`). -/
@[expose] def rippleSumBit (a b k : Fin 64 → ZMod 2) (i : Fin 65) : ZMod 2 :=
  if h : i.val < 64 then
    let kPrev : ZMod 2 := if h0 : i.val = 0 then 0 else k ⟨i.val - 1, by omega⟩
    a ⟨i.val, h⟩ + b ⟨i.val, h⟩ + kPrev
  else
    k ⟨63, by decide⟩

/-- Exact `65`-bit ripple-carry balance constraints matching `SpendRelation::constraints` in
`vole-mole-rs/src/act/spend.rs:119-130`. -/
@[expose] def rippleBalance65Constraints (t x tNext d k1 k2 : Fin 64 → ZMod 2) : Prop :=
  rippleCarryConstraints t x k1 ∧
  rippleCarryConstraints tNext d k2 ∧
  ∀ i : Fin 65, rippleSumBit t x k1 i + rippleSumBit tNext d k2 i = 0

/-- Deterministic witness carry generator matching `carries(a, b)` in `src/act/spend.rs:49-57`. -/
@[expose] def encodeRippleCarries (a b : Fin 64 → ZMod 2) : Fin 64 → ZMod 2 :=
  fun i => carryChain (i.val + 1)
    (fun j => a ⟨j.val, by omega⟩) (fun j => b ⟨j.val, by omega⟩) 0

private lemma carryChain_snoc (n : ℕ) (u v : Fin (n + 1) → ZMod 2) (c0 : ZMod 2) :
    carryChain (n + 1) u v c0 =
      u (Fin.last n) * v (Fin.last n) + (u (Fin.last n) + v (Fin.last n)) *
        carryChain n (fun j => u j.castSucc) (fun j => v j.castSucc) c0 := by
  induction n generalizing c0 with
  | zero =>
    rw [carryChain_succ, carryChain_zero, carryChain_zero]
    rfl
  | succ n ih =>
    rw [carryChain_succ, ih (fun j => u j.succ) (fun j => v j.succ), carryChain_succ]
    rfl

private lemma encodeRippleCarries_sat (a b : Fin 64 → ZMod 2) :
    rippleCarryConstraints a b (encodeRippleCarries a b) := by
  rintro ⟨m, hm⟩
  cases m with
  | zero =>
    dsimp only [encodeRippleCarries]
    rw [dite_eq_left rfl, carryChain_succ, carryChain_zero]
    rfl
  | succ m' =>
    dsimp only [encodeRippleCarries]
    rw [dite_eq_right (Nat.succ_ne_zero m')]
    have hsn := carryChain_snoc (m' + 1)
      (fun j : Fin (m' + 2) => a ⟨j.val, by omega⟩)
      (fun j : Fin (m' + 2) => b ⟨j.val, by omega⟩) 0
    change carryChain (m' + 1 + 1) (fun j => a ⟨j.val, by omega⟩)
        (fun j => b ⟨j.val, by omega⟩) 0 =
      a ⟨m' + 1, hm⟩ * b ⟨m' + 1, hm⟩ + (a ⟨m' + 1, hm⟩ + b ⟨m' + 1, hm⟩) *
        carryChain (m' + 1) (fun j => a ⟨j.val, by omega⟩) (fun j => b ⟨j.val, by omega⟩) 0
    simpa only [Fin.val_last, Fin.val_castSucc] using hsn

private lemma fullAdder_nat_eq (x y z : ZMod 2) :
    x.val + y.val + z.val = (x + y + z).val + 2 * (x * y + (x + y) * z).val := by
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one y with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one z with rfl | rfl <;> rfl

private lemma ripple_sum_eq_bitsToNat {a b k : Fin 64 → ZMod 2}
    (hk : rippleCarryConstraints a b k) :
    bitsToNat 64 a + bitsToNat 64 b = bitsToNat 65 (rippleSumBit a b k) := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ 64),
      (∑ j : Fin m, (a ⟨j.val, by omega⟩).val * 2 ^ j.val) +
      (∑ j : Fin m, (b ⟨j.val, by omega⟩).val * 2 ^ j.val) =
      (∑ j : Fin m, (rippleSumBit a b k ⟨j.val, by omega⟩).val * 2 ^ j.val) +
      2 ^ m * (if h : m = 0 then 0 else (k ⟨m - 1, by omega⟩).val) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm64 : m < 64 := by omega
      have hprev := ih (by omega)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      set kp : ZMod 2 := if h0 : m = 0 then 0 else k ⟨m - 1, by omega⟩
      have hkpVal : (if h : m = 0 then 0 else (k ⟨m - 1, by omega⟩).val) = kp.val := by
        by_cases h0 : m = 0 <;> simp [kp, h0]
      have hki : k ⟨m, hm64⟩ = a ⟨m, hm64⟩ * b ⟨m, hm64⟩ + (a ⟨m, hm64⟩ + b ⟨m, hm64⟩) * kp :=
        hk ⟨m, hm64⟩
      have hbit : rippleSumBit a b k ⟨m, by omega⟩ = a ⟨m, hm64⟩ + b ⟨m, hm64⟩ + kp := by
        simp only [rippleSumBit, hm64, ↓reduceDIte, kp]
      have hfa := congrArg (· * 2 ^ m) (fullAdder_nat_eq (a ⟨m, hm64⟩) (b ⟨m, hm64⟩) kp)
      simp only [Nat.add_mul, Nat.mul_assoc] at hfa
      rw [hkpVal, mul_comm (2 ^ m)] at hprev
      rw [hbit, hki, Nat.pow_succ, mul_comm (2 ^ m) 2, mul_assoc, mul_comm (2 ^ m)]
      omega
  have h64 := hprefix 64 le_rfl
  simp only [show (64 : ℕ) ≠ 0 by decide, ↓reduceDIte] at h64
  rw [bitsToNat_eq_sum 64 a, bitsToNat_eq_sum 64 b, bitsToNat_eq_sum 65 (rippleSumBit a b k)]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have htop : rippleSumBit a b k (Fin.last 64) = k ⟨63, by decide⟩ := by
    simp [rippleSumBit]
  simp only [Fin.val_castSucc, Fin.val_last, htop, mul_comm _ (2 ^ 64)]
  exact h64

/-- Exact soundness and completeness of the `65`-bit ripple-carry balance constraints:
`∃ k1 k2, rippleBalance65Constraints t x tNext d k1 k2` iff `t + x = tNext + d` in `ℕ`. -/
theorem rippleBalance65Constraints_iff (t x tNext d : Fin 64 → ZMod 2) :
    (∃ k1 k2, rippleBalance65Constraints t x tNext d k1 k2) ↔
      bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tNext + bitsToNat 64 d := by
  constructor
  · rintro ⟨k1, k2, hk1, hk2, hsum⟩
    have hvec : rippleSumBit t x k1 = rippleSumBit tNext d k2 :=
      funext fun i => CharTwo.add_eq_zero.mp (hsum i)
    rw [ripple_sum_eq_bitsToNat hk1, ripple_sum_eq_bitsToNat hk2, hvec]
  · intro hbal
    refine ⟨encodeRippleCarries t x, encodeRippleCarries tNext d,
      encodeRippleCarries_sat t x, encodeRippleCarries_sat tNext d, ?_⟩
    have hbits : bitsToNat 65 (rippleSumBit t x (encodeRippleCarries t x)) =
        bitsToNat 65 (rippleSumBit tNext d (encodeRippleCarries tNext d)) := by
      rw [← ripple_sum_eq_bitsToNat (encodeRippleCarries_sat t x),
        ← ripple_sum_eq_bitsToNat (encodeRippleCarries_sat tNext d), hbal]
    have hvec := bitsToNat_injective 65 hbits
    intro i
    exact CharTwo.add_eq_zero.mpr (congrFun hvec i)

/-- Public spend statement for `vole-mole-rs` (`653e0e88`) `SpendRelation` (`hash_instance` binds
`pk`, `nf`, `debit`, `cNext`, `ctxCred`, `chal`). -/
structure VoleAct653SpendStmt (PK : Type) where
  /-- Moderator verification key `vk` (`= pk`). -/
  pk : PK
  /-- `32`-byte credential context `ctx_cred`. -/
  ctxCred : FixedBytes 32
  /-- `32`-byte spend `challenge_digest`. -/
  chal : FixedBytes 32
  /-- `24`-byte squeezed nullifier `nf`. -/
  nf : FixedBytes 24
  /-- Public credit debit `d` (`≤ u64Max`). -/
  debit : ℕ
  /-- `32`-byte change commitment `c_next`. -/
  cNext : FixedBytes 32
  deriving DecidableEq

/-- Private spend witness for `vole-mole-rs` (`653e0e88`) `SpendRelation` (`r` placed first for
`REUSE_CRT_WITNESS = true`). -/
structure VoleAct653SpendWit (Sig : Type) where
  /-- `24`-byte secret opening `r` (`r[0..16]` is the `128`-bit CRT witness prefix). -/
  r : FixedBytes 24
  /-- Old committed credit `t` (`≤ u64Max`). -/
  t : ℕ
  /-- Old tag-bound delta `x` (`≤ u64Max`). -/
  x : ℕ
  /-- Secret `is_init` flag (`true` for freshly issued credentials). -/
  isInit : Bool
  /-- `16`-byte signing salt bound into `Tag`. -/
  salt : FixedBytes 16
  /-- `32`-byte old commitment `c = Com(t, r).1`. -/
  c : FixedBytes 32
  /-- Issuer UOV preimage / signature `s` on `Tag(c, x, salt, ctx_cred, is_init)`. -/
  s : Sig
  /-- Change token's committed credit `t_next` (`≤ u64Max`). -/
  tNext : ℕ
  /-- `24`-byte fresh opening `r_next` for `c_next`. -/
  rNext : FixedBytes 24
  deriving DecidableEq

/-- Exact semantic spend relation for `vole-mole-rs` (`653e0e88`) with squeezed
`(c, nf) = Com(t, r)` and salted `Tag(c, x, salt, ctx_cred, is_init)`. -/
structure VoleAct653SpendRel {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleAct653SpendStmt PK) (wit : VoleAct653SpendWit Sig) : Prop where
  /-- Old committed credit fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Old tag-bound delta fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- New committed credit fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public debit fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- Exact `65`-bit non-wrapping balance equation `t + x = t_next + debit`. -/
  balance_eq : wit.t + wit.x = wit.tNext + stmt.debit
  /-- Proof-free issuance guard: initial credentials must commit `t = 0`. -/
  init_guard : wit.isInit = true → wit.t = 0
  /-- Old commitment matches squeezed `Com(t, r)[0..32]`. -/
  com_eq : voleAct653Com π wit.t wit.r = wit.c
  /-- Revealed nullifier matches squeezed `Com(t, r)[32..56]`. -/
  nf_eq : voleAct653Nf π wit.t wit.r = stmt.nf
  /-- Issuer signature verifies on salted `Tag(c, x, salt, ctx_cred, is_init)`. -/
  sig_valid : sig.verify stmt.pk
    (voleAct653Tag π wit.c wit.x wit.salt stmt.ctxCred wit.isInit) wit.s = true
  /-- New commitment matches squeezed `Com(t_next, r_next)[0..32]`. -/
  comNext_eq : voleAct653Com π wit.tNext wit.rNext = stmt.cNext

/-- Computable Boolean checker equivalent to `VoleAct653SpendRel`. -/
@[expose] def checkVoleAct653SpendRel {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleAct653SpendStmt PK) (wit : VoleAct653SpendWit Sig) : Bool :=
  decide (wit.t ≤ u64Max) &&
  decide (wit.x ≤ u64Max) &&
  decide (wit.tNext ≤ u64Max) &&
  decide (stmt.debit ≤ u64Max) &&
  decide (wit.t + wit.x = wit.tNext + stmt.debit) &&
  (!wit.isInit || decide (wit.t = 0)) &&
  decide (voleAct653Com π wit.t wit.r = wit.c) &&
  decide (voleAct653Nf π wit.t wit.r = stmt.nf) &&
  sig.verify stmt.pk (voleAct653Tag π wit.c wit.x wit.salt stmt.ctxCred wit.isInit) wit.s &&
  decide (voleAct653Com π wit.tNext wit.rNext = stmt.cNext)

/-- `checkVoleAct653SpendRel` returns `true` iff `VoleAct653SpendRel` holds. -/
theorem checkVoleAct653SpendRel_eq_true_iff {PK SK Sig : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleAct653SpendStmt PK) (wit : VoleAct653SpendWit Sig) :
    checkVoleAct653SpendRel π sig stmt wit = true ↔ VoleAct653SpendRel π sig stmt wit := by
  have hinit : ((!wit.isInit || decide (wit.t = 0)) = true) ↔ (wit.isInit = true → wit.t = 0) := by
    cases wit.isInit <;> simp
  simp only [checkVoleAct653SpendRel, Bool.and_eq_true, decide_eq_true_eq, hinit]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, hx⟩, htn⟩, hd⟩, hbal⟩, hi⟩, hc⟩, hnf⟩, hsig⟩, hcn⟩
    exact ⟨ht, hx, htn, hd, hbal, hi, hc, hnf, hsig, hcn⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h.t_le, h.x_le⟩, h.tNext_le⟩, h.debit_le⟩, h.balance_eq⟩,
      h.init_guard⟩, h.com_eq⟩, h.nf_eq⟩, h.sig_valid⟩, h.comNext_eq⟩

/-- Auxiliary circuit witness for `vole-mole-rs` (`653e0e88`) `SpendRelation`: three `s7`
`Keccak-p[800, 12]` MitM states (`Com`, `Tag`, `Com_next`), two `64`-bit ripple-carry vectors
(`k1`, `k2`), and the `1`-byte padded `is_init` flag byte. -/
structure VoleAct653SpendAux where
  /-- Round-`7` MitM state for `Com(t, r) = (c, nf)`. -/
  s7ComOld : KState (ZMod 2)
  /-- Round-`7` MitM state for `Tag(c, x, salt, ctx_cred, is_init)`. -/
  s7Tag : KState (ZMod 2)
  /-- Round-`7` MitM state for `Com(t_next, r_next) = (c_next, _)`. -/
  s7ComNew : KState (ZMod 2)
  /-- `64`-bit ripple carries for `t + x`. -/
  carries1 : Fin 64 → ZMod 2
  /-- `64`-bit ripple carries for `t_next + debit`. -/
  carries2 : Fin 64 → ZMod 2
  /-- Padded flag byte (bit `0 = is_init`, bits `1..7 = 0`). -/
  flagByte : Fin 8 → ZMod 2

/-- `ZMod 2`-wired `vole-mole-rs` (`653e0e88`) spend circuit combining the three `KP800` `s7` MitM
calls (`Com`, `Tag`, `Com_next`), the `65`-bit ripple-carry balance constraints,
`flagByteConstraints`, `initZeroConstraints`, and abstract `sig.verify` on the `45`-byte `Tag`
output. -/
structure VoleAct653SpendCircuit {PK SK Sig : Type}
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleAct653SpendStmt PK) (wit : VoleAct653SpendWit Sig)
    (aux : VoleAct653SpendAux) : Prop where
  /-- Old committed credit `t` fits in `u64`. -/
  t_le : wit.t ≤ u64Max
  /-- Old tag-bound delta `x` fits in `u64`. -/
  x_le : wit.x ≤ u64Max
  /-- New committed credit `tNext` fits in `u64`. -/
  tNext_le : wit.tNext ≤ u64Max
  /-- Public debit fits in `u64`. -/
  debit_le : stmt.debit ≤ u64Max
  /-- `Com(t, r)` round-`4` MitM meet constraint. -/
  comOld_meet :
    meetResidual rc
      (fixedBytes100ToKState (voleAct653ComState ⟨natToFixedBytesLE 8 wit.t, wit.r⟩))
      aux.s7ComOld = 0
  /-- `Com(t, r)` squeezed `32`-byte commitment output `out[0..32] = c`. -/
  comOld_out :
    (kp800StateSplitEquiv (kStateToFixedBytes100 (forward5 rc aux.s7ComOld))).1 = wit.c
  /-- `Com(t, r)` squeezed `24`-byte nullifier output `out[32..56] = nf`. -/
  comOld_nf :
    (voleAct653NfSplitEquiv (kStateToFixedBytes100 (forward5 rc aux.s7ComOld))).1 = stmt.nf
  /-- `Tag(c, x, salt, ctx_cred, is_init)` round-`4` MitM meet constraint. -/
  tag_meet :
    meetResidual rc
      (fixedBytes100ToKState (voleAct653TagState
        ⟨wit.c, natToFixedBytesLE 8 wit.x, wit.salt, stmt.ctxCred, wit.isInit⟩))
      aux.s7Tag = 0
  /-- Signature verification on the `45`-byte `Tag` output prefix. -/
  sig_ok :
    sig.verify stmt.pk
      (uovTargetOutputEquiv (kStateToFixedBytes100 (forward5 rc aux.s7Tag))).1 wit.s = true
  /-- `Com(t_next, r_next)` round-`4` MitM meet constraint. -/
  comNew_meet :
    meetResidual rc
      (fixedBytes100ToKState (voleAct653ComState ⟨natToFixedBytesLE 8 wit.tNext, wit.rNext⟩))
      aux.s7ComNew = 0
  /-- `Com(t_next, r_next)` squeezed `32`-byte change commitment `out[0..32] = c_next`. -/
  comNew_out :
    (kp800StateSplitEquiv (kStateToFixedBytes100 (forward5 rc aux.s7ComNew))).1 = stmt.cNext
  /-- Exact `65`-bit ripple-carry balance constraints `t + x = t_next + debit`. -/
  balance_ok :
    rippleBalance65Constraints
      (fixedBytesToBits (natToFixedBytesLE 8 wit.t))
      (fixedBytesToBits (natToFixedBytesLE 8 wit.x))
      (fixedBytesToBits (natToFixedBytesLE 8 wit.tNext))
      (fixedBytesToBits (natToFixedBytesLE 8 stmt.debit))
      aux.carries1 aux.carries2
  /-- Flag byte bit `0` equals `wit.isInit`. -/
  flag_bit0 : aux.flagByte 0 = BitString.bitVal (ZMod 2) wit.isInit
  /-- Flag byte satisfies booleanity and zero-padding in bits `1..7`. -/
  flag_ok : flagByteConstraints aux.flagByte
  /-- Quadratic `is_init * t_j = 0` constraint on all `64` bits of `t`. -/
  init_zero : initZeroConstraints (aux.flagByte 0) (fixedBytesToBits (natToFixedBytesLE 8 wit.t))

private lemma bitsToNat_u64_le {n : ℕ} (hn : n ≤ u64Max) :
    bitsToNat 64 (fixedBytesToBits (natToFixedBytesLE 8 n)) = n :=
  bitsToNat_fixedBytesToBits_natToFixedBytesLE (k := 8) (Nat.lt_of_le_of_lt hn u64Max_lt_pow64)

/-- Exact circuit-to-relation equivalence at `keccakP800Perm rc`:
`∃ aux, VoleAct653SpendCircuit rc sig stmt wit aux` iff `VoleAct653SpendRel (keccakP800Perm rc) sig
stmt wit`. -/
theorem voleAct653SpendCircuit_iff {PK SK Sig : Type}
    (rc : Fin 12 → Fin 32 → Bool)
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (stmt : VoleAct653SpendStmt PK) (wit : VoleAct653SpendWit Sig) :
    (∃ aux : VoleAct653SpendAux, VoleAct653SpendCircuit rc sig stmt wit aux) ↔
      VoleAct653SpendRel (keccakP800Perm rc) sig stmt wit := by
  constructor
  · rintro ⟨aux, h⟩
    have hOld := (meetResidual_eq_zero_iff rc _ aux.s7ComOld).mp h.comOld_meet
    have hTag := (meetResidual_eq_zero_iff rc _ aux.s7Tag).mp h.tag_meet
    have hNew := (meetResidual_eq_zero_iff rc _ aux.s7ComNew).mp h.comNew_meet
    have hBal := (rippleBalance65Constraints_iff _ _ _ _).mp
      ⟨aux.carries1, aux.carries2, h.balance_ok⟩
    rw [bitsToNat_u64_le h.t_le, bitsToNat_u64_le h.x_le, bitsToNat_u64_le h.tNext_le,
      bitsToNat_u64_le h.debit_le] at hBal
    exact
      { t_le := h.t_le
        x_le := h.x_le
        tNext_le := h.tNext_le
        debit_le := h.debit_le
        balance_eq := hBal
        init_guard := fun hinit => by
          have hbits := (initZeroConstraints_iff_imp (h.flag_ok.1 0) _).mp h.init_zero
            (by simp only [h.flag_bit0, hinit, BitString.bitVal_true])
          exact (bitsToNat_u64_le h.t_le).symm.trans ((bitsToNat_eq_zero_iff 64 _).mpr hbits)
        com_eq := by
          simpa only [voleAct653Com, keccakP800Perm_apply, ← hOld] using h.comOld_out
        nf_eq := by
          simpa only [voleAct653Nf, keccakP800Perm_apply, ← hOld] using h.comOld_nf
        sig_valid := by
          simpa only [voleAct653Tag, keccakP800Perm_apply, ← hTag] using h.sig_ok
        comNext_eq := by
          simpa only [voleAct653Com, keccakP800Perm_apply, ← hNew] using h.comNew_out }
  · intro h
    let tb := fixedBytesToBits (natToFixedBytesLE 8 wit.t)
    let xb := fixedBytesToBits (natToFixedBytesLE 8 wit.x)
    let tnb := fixedBytesToBits (natToFixedBytesLE 8 wit.tNext)
    let db := fixedBytesToBits (natToFixedBytesLE 8 stmt.debit)
    obtain ⟨k1, k2, hbal⟩ := (rippleBalance65Constraints_iff tb xb tnb db).mpr (by
      rw [bitsToNat_u64_le h.t_le, bitsToNat_u64_le h.x_le, bitsToNat_u64_le h.tNext_le,
        bitsToNat_u64_le h.debit_le]
      exact h.balance_eq)
    let fb : Fin 8 → ZMod 2 := fun i => if i = 0 then BitString.bitVal (ZMod 2) wit.isInit else 0
    have hfb : flagByteConstraints fb := (flagByteConstraints_iff fb).mpr
      ⟨by cases hi : wit.isInit <;> simp [fb, hi], fun i hi => ite_eq_right hi⟩
    refine ⟨⟨middle3 rc (forward4 rc (fixedBytes100ToKState
          (voleAct653ComState ⟨natToFixedBytesLE 8 wit.t, wit.r⟩))),
        middle3 rc (forward4 rc (fixedBytes100ToKState
          (voleAct653TagState
            ⟨wit.c, natToFixedBytesLE 8 wit.x, wit.salt, stmt.ctxCred, wit.isInit⟩))),
        middle3 rc (forward4 rc (fixedBytes100ToKState
          (voleAct653ComState ⟨natToFixedBytesLE 8 wit.tNext, wit.rNext⟩))),
        k1, k2, fb⟩,
      { t_le := h.t_le
        x_le := h.x_le
        tNext_le := h.tNext_le
        debit_le := h.debit_le
        comOld_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        comOld_out := by simpa only [voleAct653Com, keccakP800Perm_apply] using h.com_eq
        comOld_nf := by simpa only [voleAct653Nf, keccakP800Perm_apply] using h.nf_eq
        tag_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        sig_ok := by simpa only [voleAct653Tag, keccakP800Perm_apply] using h.sig_valid
        comNew_meet := (meetResidual_eq_zero_iff _ _ _).mpr rfl
        comNew_out := by simpa only [voleAct653Com, keccakP800Perm_apply] using h.comNext_eq
        balance_ok := hbal
        flag_bit0 := rfl
        flag_ok := hfb
        init_zero := (initZeroConstraints_iff_imp (hfb.1 0) tb).mpr fun hb0 => by
          have hinit : wit.isInit = true := by
            cases hi : wit.isInit <;> simp [fb, hi] at hb0 ⊢
          exact (bitsToNat_eq_zero_iff 64 tb).mp
            ((bitsToNat_u64_le h.t_le).trans (h.init_guard hinit)) }⟩

/-! ### Concrete `vole-mole-rs` (`653e0e88`) `ACT.Scheme` and multi-round correctness -/

/-- Client one-shot pending issuance state matching `PendingCredential { r, c, ctx_cred }`. -/
structure VoleAct653PendingToken where
  /-- `24`-byte secret commitment opening `r`. -/
  r : FixedBytes 24
  /-- `32`-byte credential context `ctx_cred` re-checked on finalization. -/
  ctxCred : FixedBytes 32
  /-- Cached `32`-byte commitment `c = Com(0, r).1`. -/
  c : FixedBytes 32
  deriving DecidableEq

/-- Client finalized credential matching `Credential { t, r, x, is_init, salt, s }`. -/
structure VoleAct653Token (Sig : Type) where
  /-- Committed balance `t` (`0` for freshly issued credentials). -/
  t : ℕ
  /-- `24`-byte secret opening `r`. -/
  r : FixedBytes 24
  /-- Tag-bound initial balance or refund `x`. -/
  x : ℕ
  /-- Secret `is_init` flag (`true` at issuance, `false` after spend update). -/
  isInit : Bool
  /-- `16`-byte signing salt bound into `Tag`. -/
  salt : FixedBytes 16
  /-- Issuer signature `s` on `Tag(Com(t, r).1, x, salt, ctx_cred, is_init)`. -/
  s : Sig
  deriving DecidableEq

/-- Client one-shot pending spend state matching
`PendingSpend { t_next, r_next, c_next, ctx_cred }`. -/
structure VoleAct653PendingSpend where
  /-- Committed remaining balance `t_next = t + x - debit`. -/
  tNext : ℕ
  /-- `24`-byte fresh opening `r_next`. -/
  rNext : FixedBytes 24
  /-- `32`-byte credential context `ctx_cred` re-checked on finalization. -/
  ctxCred : FixedBytes 32
  /-- Cached `32`-byte change commitment `c_next = Com(t_next, r_next).1`. -/
  cNext : FixedBytes 32
  deriving DecidableEq

/-- Wire issuance response `(amount, salt, sig)` matching `issue_response` (`8 + 16 + N` bytes). -/
structure VoleAct653IssueResponse (Sig : Type) where
  /-- Moderator-assigned initial balance `c₀`. -/
  amount : ℕ
  /-- Fresh `16`-byte signing salt. -/
  salt : FixedBytes 16
  /-- Issuer signature on `Tag(c, amount, salt, ctx_cred, true)`. -/
  sig : Sig
  deriving DecidableEq

/-- Wire spend/refund response `(refund, salt, sig)` matching `issue_refund` (`8 + 16 + N` bytes).
-/
structure VoleAct653SpendResponse (Sig : Type) where
  /-- Moderator-assigned refund amount `x'`. -/
  refund : ℕ
  /-- Fresh `16`-byte signing salt. -/
  salt : FixedBytes 16
  /-- Issuer signature on `Tag(c_next, refund, salt, ctx_cred, false)`. -/
  sig : Sig
  deriving DecidableEq

/-- `ACT.Types` for `vole-mole-rs` (`653e0e88`): proof-free bare `FixedBytes 32` issuance request,
squeezed `24`-byte nullifiers, `32`-byte contexts and challenges, and salted responses. -/
abbrev voleAct653Types (PK SK Sig SpendProof : Type) : ACT.Types where
  PK := PK
  VK := PK
  SK := SK
  Context := FixedBytes 32
  Challenge := FixedBytes 32
  Nullifier := FixedBytes 24
  PendingToken := VoleAct653PendingToken
  Token := VoleAct653Token Sig
  PendingSpend := VoleAct653PendingSpend
  RefundState := ActRefundState (FixedBytes 32) (FixedBytes 32)
  IssueRequest := FixedBytes 32
  IssueResponse := VoleAct653IssueResponse Sig
  SpendRequest := ActSpendRequest (FixedBytes 24) (FixedBytes 32) SpendProof
  SpendResponse := VoleAct653SpendResponse Sig

/-- Concrete `ACT.Scheme` matching `vole-mole-rs` (`653e0e88`):
* `componentwise := true`, `maxCredit := u64Max` (`2^64 - 1`).
* Proof-free salted issuance: client sends bare `c = Com(0, r).1`; moderator samples uniform
  `16`-byte `salt` and signs `Tag(c, c₀, salt, ctx_cred, true)`.
* Squeezed nullifier spend: `spendReq` computes `(c, nf) = (voleAct653Com π t r,
  voleAct653Nf π t r)` and proves `VoleAct653SpendRel`.
* `finalizeSpend` accepts any `resp.refund ≤ u64Max` (even when `t_next + resp.refund > u64Max`),
  while `spendReq` enforces `t + x - debit ≤ u64Max`. -/
@[expose] noncomputable def voleAct653Scheme {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof) :
    ACT.Scheme (voleAct653Types PK SK Sig SpendProof) where
  maxCredit := u64Max
  maxCredit_pos := by decide
  componentwise := true
  keyGen := (fun kp => ⟨kp.1, kp.1, kp.2⟩) <$> sig.keyGen
  issueReq c₀ ctxCred :=
    if !decide (c₀ ≤ u64Max) then pure none
    else do
      let r ← ProbComp.uniform (FixedBytes 24)
      let c := voleAct653Com π 0 r
      return some (⟨r, ctxCred, c⟩, c)
  issueResp sk c c₀ ctxCred :=
    if !decide (c₀ ≤ u64Max) then pure none
    else do
      let salt ← ProbComp.uniform (FixedBytes 16)
      let s ← sig.sign sk (voleAct653Tag π c c₀ salt ctxCred true)
      return some ⟨c₀, salt, s⟩
  finalizeIssue pend pk c₀ ctxCred resp :=
    if decide (resp.amount = c₀ ∧ pend.ctxCred = ctxCred ∧ c₀ ≤ u64Max) &&
        sig.verify pk (voleAct653Tag π pend.c c₀ resp.salt ctxCred true) resp.sig then
      some ⟨0, pend.r, c₀, true, resp.salt, resp.sig⟩
    else none
  balance tok := tok.t + tok.x
  spendReq tok pk ctxCred chal debit :=
    let c := voleAct653Com π tok.t tok.r
    let nf := voleAct653Nf π tok.t tok.r
    if !(decide (tok.t ≤ u64Max ∧ tok.x ≤ u64Max ∧ debit ≤ u64Max ∧
            debit ≤ tok.t + tok.x ∧ tok.t + tok.x - debit ≤ u64Max) &&
        (!tok.isInit || decide (tok.t = 0)) &&
        sig.verify pk (voleAct653Tag π c tok.x tok.salt ctxCred tok.isInit) tok.s) then
      pure none
    else do
      let rNext ← ProbComp.uniform (FixedBytes 24)
      let tNext := tok.t + tok.x - debit
      let cNext := voleAct653Com π tNext rNext
      let stmt : VoleAct653SpendStmt PK := ⟨pk, ctxCred, chal, nf, debit, cNext⟩
      let wit : VoleAct653SpendWit Sig :=
        ⟨tok.r, tok.t, tok.x, tok.isInit, tok.salt, c, tok.s, tNext, rNext⟩
      let pf ← spendSys.prove stmt wit
      return some (⟨tNext, rNext, ctxCred, cNext⟩, ⟨nf, debit, cNext, pf⟩)
  verifySpend vk req ctxCred chal :=
    if decide (req.debit ≤ u64Max) &&
        spendSys.verify ⟨vk, ctxCred, chal, req.nf, req.debit, req.cNext⟩ req.proof then
      some ⟨req.nf, req.debit, ⟨req.cNext, ctxCred⟩⟩
    else none
  issueRefund sk refSt refund :=
    if !decide (refund ≤ u64Max) then pure none
    else do
      let salt ← ProbComp.uniform (FixedBytes 16)
      let s ← sig.sign sk (voleAct653Tag π refSt.cNext refund salt refSt.ctxIss false)
      return some ⟨refund, salt, s⟩
  parseRefund resp := some resp.refund
  finalizeSpend psp pk ctxCred resp :=
    if decide (psp.ctxCred = ctxCred ∧ resp.refund ≤ u64Max) &&
        sig.verify pk (voleAct653Tag π psp.cNext resp.refund resp.salt ctxCred false) resp.sig then
      some ⟨psp.tNext, psp.rNext, resp.refund, false, resp.salt, resp.sig⟩
    else none

private structure VoleAct653TokenInv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (kt : ACT.KeyTriple PK PK SK) (ctxCred : FixedBytes 32) (bal : ℕ)
    (tok : (voleAct653Types PK SK Sig SpendProof).Token) : Prop where
  keyGen_mem : (kt.pk, kt.sk) ∈ (ProbComp.eval sig.keyGen).support
  vk_eq_pk : kt.vk = kt.pk
  t_le : tok.t ≤ u64Max
  x_le : tok.x ≤ u64Max
  bal_eq : tok.t + tok.x = bal
  init_guard : tok.isInit = true → tok.t = 0
  sig_valid : sig.verify kt.pk
    (voleAct653Tag π (voleAct653Com π tok.t tok.r) tok.x tok.salt ctxCred tok.isInit) tok.s = true

private lemma voleAct653_spendGuard_eq_true {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    {kt : ACT.KeyTriple PK PK SK} {ctxCred : FixedBytes 32} {bal debit : ℕ}
    {tok : (voleAct653Types PK SK Sig SpendProof).Token}
    (hinv : VoleAct653TokenInv (SpendProof := SpendProof) π sig kt ctxCred bal tok)
    (hfit : debit ≤ bal ∧ debit ≤ u64Max ∧ bal - debit ≤ u64Max) :
    (decide (tok.t ≤ u64Max ∧ tok.x ≤ u64Max ∧ debit ≤ u64Max ∧
        debit ≤ tok.t + tok.x ∧ tok.t + tok.x - debit ≤ u64Max) &&
      (!tok.isInit || decide (tok.t = 0)) &&
      sig.verify kt.pk
        (voleAct653Tag π (voleAct653Com π tok.t tok.r) tok.x tok.salt ctxCred tok.isInit) tok.s) =
      true := by
  have hbal := hinv.bal_eq
  obtain ⟨_, _, _⟩ := hfit
  have hinit : (!tok.isInit || decide (tok.t = 0)) = true := by
    cases hi : tok.isInit
    · rfl
    · simp [hinv.init_guard hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hinit, hinv.sig_valid, and_true]
  exact ⟨hinv.t_le, hinv.x_le, by omega, by omega, by omega⟩

private lemma voleAct653_reachableToken_inv {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    {kt : ACT.KeyTriple PK PK SK} {ctxCred : FixedBytes 32} {bal : ℕ}
    {tok : (voleAct653Types PK SK Sig SpendProof).Token}
    (htok : (voleAct653Scheme π sig spendSys).ReachableToken kt ctxCred bal tok) :
    VoleAct653TokenInv (SpendProof := SpendProof) π sig kt ctxCred bal tok := by
  induction htok with
  | @of_issue c₀ pend req resp tok hkey _ hc₀_le hreq _ hfin =>
    change c₀ ≤ u64Max at hc₀_le
    supp_cases hkey [voleAct653Scheme] with ⟨kp, hkp, rfl⟩
    supp_cases hreq [voleAct653Scheme, hc₀_le, decide_true, Bool.not_true, Bool.false_eq_true]
    dsimp only [voleAct653Scheme] at hfin
    split at hfin
    · rename_i hcond
      cases hfin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hkp, rfl, Nat.zero_le _, hc₀_le, zero_add _, fun _ => rfl, hcond.2⟩
    · cases hfin
  | @of_spend_refund bal debit refund chal tok tok' psp sreq vs sresp hprev _ hfit hcap
      hsreq _ href hfin ih =>
    change refund ≤ u64Max at hcap
    change debit ≤ bal ∧ debit ≤ u64Max ∧ bal - debit ≤ u64Max at hfit
    have hbal := ih.bal_eq
    have hguard := voleAct653_spendGuard_eq_true π sig ih hfit
    supp_cases hsreq [voleAct653Scheme, hguard, Bool.not_true, Bool.false_eq_true]
    supp_cases href [voleAct653Scheme, hcap, decide_true, Bool.not_true, Bool.false_eq_true]
    dsimp only [voleAct653Scheme] at hfin
    split at hfin
    · rename_i hcond
      cases hfin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ih.keyGen_mem, ih.vk_eq_pk, by dsimp only; omega, hcap, by dsimp only; omega,
        fun h => Bool.noConfusion h, hcond.2⟩
    · cases hfin

/-- Full multi-round `ACT.Scheme.Correct` for `voleAct653Scheme` over any signature scheme `sig`
satisfying `sig.Correct` and any complete `spendSys` matching `VoleAct653SpendRel`. -/
theorem voleAct653Scheme_correct {PK SK Sig SpendProof : Type}
    (π : Equiv.Perm (FixedBytes 100))
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig) (hSig : sig.Correct)
    (spendSys : PresentationSystem (VoleAct653SpendStmt PK) (VoleAct653SpendWit Sig) SpendProof)
    (hSpend : spendSys.Complete)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔ VoleAct653SpendRel π sig stmt wit) :
    (voleAct653Scheme π sig spendSys).Correct := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro c₀ ctxCred ireq? _ hc₀_le hreq
    change c₀ ≤ u64Max at hc₀_le
    supp_cases hreq [voleAct653Scheme, hc₀_le, decide_true, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, _, rfl⟩
  · intro kt c₀ ctxCred pend req iresp? _ _ hc₀_le _ hresp
    change c₀ ≤ u64Max at hc₀_le
    supp_cases hresp [voleAct653Scheme, hc₀_le, decide_true, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  · intro kt c₀ ctxCred pend req iresp hkey _ hc₀_le hreq hresp
    change c₀ ≤ u64Max at hc₀_le
    supp_cases hkey [voleAct653Scheme] with ⟨kp, hkp, rfl⟩
    supp_cases hreq [voleAct653Scheme, hc₀_le, decide_true, Bool.not_true, Bool.false_eq_true]
      with ⟨r, hpair⟩
    cases hpair
    supp_cases hresp [voleAct653Scheme, hc₀_le, decide_true, Bool.not_true, Bool.false_eq_true]
      with ⟨salt, s, hs, hEq⟩
    cases hEq
    have hok := hSig kp hkp _ s hs
    exact ⟨⟨0, r, c₀, true, salt, s⟩, by simp [voleAct653Scheme, hc₀_le, hok], zero_add c₀⟩
  · intro kt ctxCred bal tok chal debit sreq? htok _ hfit hsreq
    have hguard := voleAct653_spendGuard_eq_true π sig
      (voleAct653_reachableToken_inv π sig spendSys htok) hfit
    supp_cases hsreq [voleAct653Scheme, hguard, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, _, rfl⟩
  · intro kt ctxCred bal tok chal debit psp sreq htok _ hfit hsreq
    have hinv := voleAct653_reachableToken_inv π sig spendSys htok
    have hbal := hinv.bal_eq
    change debit ≤ bal ∧ debit ≤ u64Max ∧ bal - debit ≤ u64Max at hfit
    have hguard := voleAct653_spendGuard_eq_true π sig hinv hfit
    supp_cases hsreq [voleAct653Scheme, hguard, Bool.not_true, Bool.false_eq_true]
      with ⟨rNext, pf, hpf, hpair⟩
    cases hpair
    have hver := hSpend _ _ ((hRel _ _).mpr
      ⟨hinv.t_le, hinv.x_le, by dsimp only; omega, hfit.2.1, by dsimp only; omega,
        hinv.init_guard, rfl, rfl, hinv.sig_valid, rfl⟩) pf hpf
    exact ⟨⟨voleAct653Nf π tok.t tok.r, debit, ⟨voleAct653Com π (tok.t + tok.x - debit) rNext,
      ctxCred⟩⟩, by simp [voleAct653Scheme, hinv.vk_eq_pk, hfit.2.1, hver], rfl⟩
  · intro kt ctxCred remBal psp refSt refund sresp? _ hcap href
    change refund ≤ u64Max at hcap
    supp_cases href [voleAct653Scheme, hcap, decide_true, Bool.not_true, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  · intro kt ctxCred remBal psp refSt refund sresp _ hcap href
    change refund ≤ u64Max at hcap
    supp_cases href [voleAct653Scheme, hcap, decide_true, Bool.not_true, Bool.false_eq_true]
    rfl
  · intro kt ctxCred remBal psp refSt refund sresp hpend hcap href
    change refund ≤ u64Max at hcap
    cases hpend with
    | @intro bal debit chal tok psp sreq vs htok _ hfit hsreq hver =>
      have hinv := voleAct653_reachableToken_inv π sig spendSys htok
      have hbal := hinv.bal_eq
      have hguard := voleAct653_spendGuard_eq_true π sig hinv hfit
      supp_cases hsreq [voleAct653Scheme, hguard, Bool.not_true, Bool.false_eq_true]
        with ⟨rNext, pf, _, hpair⟩
      cases hpair
      dsimp only [voleAct653Scheme] at hver
      split at hver
      · cases hver
        supp_cases href [voleAct653Scheme, hcap, decide_true, Bool.not_true, Bool.false_eq_true]
          with ⟨salt, s, hs, hEq⟩
        cases hEq
        have hok := hSig (kt.pk, kt.sk) hinv.keyGen_mem _ s hs
        exact ⟨⟨tok.t + tok.x - debit, rNext, refund, false, salt, s⟩,
          by simp [voleAct653Scheme, hcap, hok], by simp [voleAct653Scheme, hbal]⟩
      · cases hver

/-! ### Bidirectional `IdealPerm` hiding, collision, and target-preimage bridges -/

/-- `PermCommitmentSpec` for `vole-mole-rs` (`653e0e88`) `Com(t, r)` (`8`-byte `t`, `24`-byte `r`,
`32`-byte commitment digest, `68`-byte discarded tail). -/
@[expose] def voleAct653ComPermSpec :
    PermCommitmentSpec (FixedBytes 8) (FixedBytes 24) (FixedBytes 32) (FixedBytes 68)
      (FixedBytes 100) where
  stateEquiv := kp800StateSplitEquiv
  encode t r := voleAct653ComState ⟨t, r⟩
  encode_inj _ _ _ h := (VoleAct653ComInput.mk.inj (voleAct653ComState_injective h)).2

private lemma voleAct653ComPermSpec_encode_inj2 :
    Function.Injective2 voleAct653ComPermSpec.encode := fun _ _ _ _ h =>
  VoleAct653ComInput.mk.inj (voleAct653ComState_injective h)

private lemma ennreal_succProb_div_toReal {G : Game} {num den : ℕ} (hden : 0 < den)
    (h : (Game.succProbability G : ENNReal) ≤ (num : ENNReal) * (den : ENNReal)⁻¹) :
    (Game.succProbability G : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  have hden0 : (den : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  ennreal_to_real at h
  simpa only [div_eq_mul_inv] using h

private lemma idealPerm_collision_toReal_le {Digest Tail : Type}
    [Fintype Tail] [DecidableEq Digest]
    (stateEquiv : FixedBytes 100 ≃ Digest × Tail) (Valid : Finset (FixedBytes 100))
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv cTail cValid : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv)
    (hTail : Fintype.card Tail = cTail) (hValid : Valid.card = cValid)
    (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800) :
    (Game.succProbability (permCollisionGame stateEquiv Valid A) : ℝ) ≤
      (((Q_fwd + 2).choose 2 * cTail + Q_inv * cValid : ℕ) : ℝ) /
        ((2 : ℝ) ^ 800 - ((Q_fwd + Q_inv + 2 : ℕ) : ℝ)) := by
  have h := permCollision_succProbability_le stateEquiv Valid A hFwd hInv
  rw [hTail, hValid, card_fb 100 800 rfl] at h
  have hreal := ennreal_succProb_div_toReal (Nat.sub_pos_of_lt hQ) h
  rwa [Nat.cast_sub hQ.le, Nat.cast_pow, Nat.cast_ofNat] at hreal

/-- Bidirectional ideal-permutation static hiding bound for `vole-mole-rs` (`653e0e88`) `Com(t, r)`:
any `Q`-query adversary has advantage at most `2 * Q * ((2^192)⁻¹ + (2^544)⁻¹)` (reflecting the
`24`-byte opening `r` and `68`-byte hidden output tail). -/
theorem voleAct653Com_idealPerm_hiding_le (t₀ t₁ : FixedBytes 8)
    (A : FixedBytes 32 → ProbOracleComp (PermOracleSpec (FixedBytes 100)) Bool)
    {Q : ℕ} (hQ : ∀ c, ProbOracleComp.IsQueryBounded (A c) Q) :
    Game.advantage (permComHidingWorld voleAct653ComPermSpec t₀ A)
        (permComHidingWorld voleAct653ComPermSpec t₁ A) ≤
      2 * (Q : ℝ≥0) * (((2 ^ 192 : ℕ) : ℝ≥0)⁻¹ + ((2 ^ 544 : ℕ) : ℝ≥0)⁻¹) := by
  have h := permComHiding_advantage_le voleAct653ComPermSpec t₀ t₁ A hQ
  rwa [card_fb 24 192 rfl, card_fb 68 544 rfl] at h

/-- Bidirectional ideal-permutation full `(t, r)` collision-binding bound for `vole-mole-rs`
(`653e0e88`) `Com(t, r)`: any `(Q_fwd, Q_inv)`-bounded adversary finds distinct
`(t₁, r₁) ≠ (t₂, r₂)` sharing a `32`-byte commitment with probability at most
`((Q_fwd + 2).choose 2 * 2^544 + Q_inv * 2^256) / (2^800 - (Q_fwd + Q_inv + 2))`. -/
theorem voleAct653Com_idealPerm_collision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100))
      ((FixedBytes 8 × FixedBytes 24) × (FixedBytes 8 × FixedBytes 24)))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv)
    (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800) :
    (Game.succProbability (permComCollisionGame voleAct653ComPermSpec A) : ℝ) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 544 + Q_inv * 2 ^ 256 : ℕ) : ℝ) /
        ((2 : ℝ) ^ 800 - ((Q_fwd + Q_inv + 2 : ℕ) : ℝ)) := by
  have h := permComCollision_succProbability_le voleAct653ComPermSpec
    voleAct653ComPermSpec_encode_inj2 A hFwd hInv
  rw [card_fb 68 544 rfl, card_fb 8 64 rfl, card_fb 24 192 rfl, card_fb 100 800 rfl,
    ← pow_add] at h
  have hreal := ennreal_succProb_div_toReal (Nat.sub_pos_of_lt hQ) h
  rwa [Nat.cast_sub hQ.le, Nat.cast_pow, Nat.cast_ofNat] at hreal

/-- Bidirectional ideal-permutation collision bound for the squeezed `24`-byte nullifier
`nf = π(com_state(t, r))[32..56]` (`|Tail| = 2^608`, `|Valid| = 2^256`). -/
theorem voleAct653Nf_idealPerm_collision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv)
    (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800) :
    (Game.succProbability
        (permCollisionGame voleAct653NfSplitEquiv voleAct653ComValidSet A) : ℝ) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 608 + Q_inv * 2 ^ 256 : ℕ) : ℝ) /
        ((2 : ℝ) ^ 800 - ((Q_fwd + Q_inv + 2 : ℕ) : ℝ)) :=
  idealPerm_collision_toReal_le voleAct653NfSplitEquiv voleAct653ComValidSet A hFwd hInv
    (card_fb 76 608 rfl) card_voleAct653ComValidSet hQ

/-- Bidirectional ideal-permutation collision bound for fixed-context salted `Tag`
(`|Tail| = 2^440`, `|Valid| = 2^449`, matching `init_state_with_fixed::<89, 32>`). -/
theorem voleAct653TagForCtx_idealPerm_collision_le (ctx : FixedBytes 32)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv)
    (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800) :
    (Game.succProbability
        (permCollisionGame uovTargetOutputEquiv (voleAct653TagValidSetForCtx ctx) A) : ℝ) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 440 + Q_inv * 2 ^ 449 : ℕ) : ℝ) /
        ((2 : ℝ) ^ 800 - ((Q_fwd + Q_inv + 2 : ℕ) : ℝ)) :=
  idealPerm_collision_toReal_le uovTargetOutputEquiv (voleAct653TagValidSetForCtx ctx) A hFwd hInv
    (card_fb 55 440 rfl) (card_voleAct653TagValidSetForCtx ctx) hQ

/-- Bidirectional ideal-permutation fixed-target preimage bound for fixed-context salted `Tag`
(`|Tail| = 2^440`, `|Valid| = 2^449`), justifying `init_state_with_fixed::<89, 32>` in
`src/circuit/keccak800.rs`: inverse queries hit `voleAct653TagValidSetForCtx ctx` with probability
`2^449 / (2^800 - Q) ≈ 2^(-351)`. -/
theorem voleAct653TagForCtx_idealPerm_targetPreimage_le (ctx : FixedBytes 32)
    (yStar : FixedBytes 45)
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv)
    (hQ : Q_fwd + Q_inv + 1 < 2 ^ 800) :
    (Game.succProbability (permComTargetPreimageGame uovTargetOutputEquiv
        (voleAct653TagValidSetForCtx ctx) yStar A) : ℝ) ≤
      (((Q_fwd + 1) * 2 ^ 440 + Q_inv * 2 ^ 449 : ℕ) : ℝ) /
        ((2 : ℝ) ^ 800 - ((Q_fwd + Q_inv + 1 : ℕ) : ℝ)) := by
  have h := permComTargetPreimage_succProbability_le uovTargetOutputEquiv
    (voleAct653TagValidSetForCtx ctx) yStar A hFwd hInv
  rw [card_fb 55 440 rfl, card_fb 100 800 rfl, card_voleAct653TagValidSetForCtx] at h
  have h' : (Game.succProbability (permComTargetPreimageGame uovTargetOutputEquiv
        (voleAct653TagValidSetForCtx ctx) yStar A) : ENNReal) ≤
      (((Q_fwd + 1) * 2 ^ 440 + Q_inv * 2 ^ 449 : ℕ) : ENNReal) *
        ((2 ^ 800 - (Q_fwd + Q_inv + 1) : ℕ) : ENNReal)⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_mul] using h
  have hreal := ennreal_succProb_div_toReal (Nat.sub_pos_of_lt hQ) h'
  rwa [Nat.cast_sub hQ.le, Nat.cast_pow, Nat.cast_ofNat] at hreal

/-- Bidirectional ideal-permutation collision bound bridging `VoleAct.Scheme`'s `actComValidSet`
(`|Valid| = 2^512`, `|Tail| = 2^544`) to `IdealPerm.Collision`. -/
theorem schemeActCom_idealPerm_collision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv)
    (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800) :
    (Game.succProbability (permCollisionGame kp800StateSplitEquiv actComValidSet A) : ℝ) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 544 + Q_inv * 2 ^ 512 : ℕ) : ℝ) /
        ((2 : ℝ) ^ 800 - ((Q_fwd + Q_inv + 2 : ℕ) : ℝ)) :=
  idealPerm_collision_toReal_le kp800StateSplitEquiv actComValidSet A hFwd hInv
    (card_fb 68 544 rfl) card_actComValidSet hQ

/-- Bidirectional ideal-permutation collision bound bridging `VoleAct.Scheme`'s four-argument
`actTagValidSet` (`|Valid| = 2^449`, `|Tail| = 2^440`) to `IdealPerm.Collision`. -/
theorem schemeActTag4_idealPerm_collision_le
    (A : ProbOracleComp (PermOracleSpec (FixedBytes 100)) (FixedBytes 100 × FixedBytes 100))
    {Q_fwd Q_inv : ℕ}
    (hFwd : IsCostBounded (Sum.elim (fun _ => 0) (permFwdCost (FixedBytes 100))) A Q_fwd)
    (hInv : IsCostBounded (Sum.elim (fun _ => 0) (permInvCost (FixedBytes 100))) A Q_inv)
    (hQ : Q_fwd + Q_inv + 2 < 2 ^ 800) :
    (Game.succProbability (permCollisionGame uovTargetOutputEquiv actTagValidSet A) : ℝ) ≤
      (((Q_fwd + 2).choose 2 * 2 ^ 440 + Q_inv * 2 ^ 449 : ℕ) : ℝ) /
        ((2 : ℝ) ^ 800 - ((Q_fwd + Q_inv + 2 : ℕ) : ℝ)) :=
  idealPerm_collision_toReal_le uovTargetOutputEquiv actTagValidSet A hFwd hInv
    (card_fb 55 440 rfl) card_actTagValidSet hQ

/-! ### Checked non-vacuity and boundary witnesses -/

private example :
    let rc : Fin 12 → Fin 32 → Bool := fun _ _ => false
    let π := keccakP800Perm rc
    let sig : Signature.Scheme Bool Bool (FixedBytes 45) (Bool × FixedBytes 45) :=
      ⟨pure (true, true), fun sk t => pure (sk, t), fun pk t s => decide (s = (pk, t))⟩
    let spendSys : PresentationSystem (VoleAct653SpendStmt Bool)
        (VoleAct653SpendWit (Bool × FixedBytes 45))
        (VoleAct653SpendWit (Bool × FixedBytes 45)) :=
      ⟨fun stmt wit => ∃ aux, VoleAct653SpendCircuit rc sig stmt wit aux,
        fun _ wit => pure wit,
        fun stmt pf => checkVoleAct653SpendRel π sig stmt pf,
        fun _ => pure ⟨0, 0, 0, false, 0, 0, (false, 0), 0, 0⟩⟩
    (voleAct653Scheme π sig spendSys).Correct ∧
      (voleAct653ComState ⟨0, 0⟩ ⟨99, by decide⟩ = 1) ∧
      (voleAct653TagState ⟨0, 0, 0, 0, true⟩ ⟨88, by decide⟩ = 1) ∧
      (voleAct653TagState ⟨0, 0, 0, 0, false⟩ ⟨99, by decide⟩ = 2) := by
  intro rc π sig spendSys
  have hSig : sig.Correct := fun keys hkeys msg s hs => by
    simp only [sig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys hs
    subst hkeys hs
    simp only [sig, decide_true]
  have hSpend : spendSys.Complete := fun stmt wit hrel pf hpf => by
    simp only [spendSys, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    exact (checkVoleAct653SpendRel_eq_true_iff π sig stmt pf).mpr
      ((voleAct653SpendCircuit_iff rc sig stmt pf).mp hrel)
  exact ⟨voleAct653Scheme_correct π sig hSig spendSys hSpend (voleAct653SpendCircuit_iff rc sig),
    by grind, by grind, by grind⟩

end Cslib.Crypto.AnonymousToken.VoleAct
