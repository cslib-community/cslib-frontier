/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMul
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHCom
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# General `n`-Party `fAuthGMW` Protocol over `fMultiHCom` and Pairwise `fHComMul`

Defines the general `n`-party hybrid protocol `authGMWHybrid n cap` and its heterogeneous
multi-session composition `authGMWProtocol n cap := composeHetFamily (authGMWHybrid n cap)
(authGMWSubFamily n cap)` over session `0` (`fMultiHCom n (authGMWMultiCap n cap)`) and
`pairCount n` pairwise `fHComMul` sessions (`(fHComMul (authGMWPairCap cap)).toProtocol.embedPair`),
targeting `fAuthGMW n cap` in this library's call-bounded, static-corruption, pull-based UC port
model (`Execution.lean`, adapting [Canetti2020], Sections 4 and 6.3; oracle call and coin counts
only, with unbounded local computation and no claim of PPT ITM UC).

Step 1 of the general `n`-party `fAuthGMW` realization under `#1212`: protocol and slot layout,
polynomial capacity closure, constant-in-`κ` call-budget bounds, additive Boolean XOR algebra
(`xorFin_and_eq_diag_xor_cross`), closed single-step evaluation laws (`closeEval_authGMWReal_*`),
general `n`-party honest share/check/opening correctness (`honestInputShares_correct`,
`honestLinGateShares_correct`, `honestAndGateShares_correct`, `honestOpen_reconstruct_eq`,
`honestSyncCheck_eq`), and an end-to-end `UC.exec` honest probe witness
(`eval_exec_authGMW_honestProbeEnv`). UC simulation and malicious realization (`AuthGMWSim.lean`,
`AuthGMWRealize.lean`) are follow-up slices under `#1212` and are not proved here.

## Protocol overview and model scope

Each logical wire `w < cap κ` is held as additive Boolean shares `(s_{w, i})_{i : Fin n}` with
`x_w = ⊕_{i : Fin n} s_{w, i}`, committed in `fMultiHCom n` (`mpGMWMultiSlot n κ w .share`) and
each pairwise `fHComMul` session (`mpGMWPairSlot κ w .share`). Cross-functionality consistency for
`share`, `locAnd`, and `cross` slots uses `κ + 1`-round masked XOR checks (`syncCommitMask`,
`syncChallenge`, `syncRespond`, `syncVerify`). `initZero` commits `false` at `mpGMWPairZero` for
`0 × 0` pads; `commitInput` shares random masks via `0 × 0` `reqMul`; linear gates (`const`,
`not`, `xor`) open `mpGMWGateOpen` in `fMultiHCom n`; `and` gates combine local `proveAnd`
products with pairwise `reqMul` cross-terms via `mpGMWLinAnd`; and `openTo w r` masks each peer
share with a fresh `0 × 0` pad in `fHComMul({j, r})`. Private state lives in
`AuthGMWHybridState.party`; `finalizeWire` and `abort` are synchronous public-control barriers
matching `fAuthGMW`'s global `wires` and `aborted` flags.

## Main definitions

* `Cslib.Crypto.Protocols.UC.xorFin`, `xorPeers`, `AuthGMWSyncKind`, `AuthGMWSyncKey`,
  `AuthGMWMultiSlot`, `AuthGMWPairSlot`, `AuthGMWMulId`, `authGMWMultiCap`, `authGMWPairCap`,
  `mpGMWMultiSlot`, `mpGMWPairSlot`, `mpGMWMulId`: XOR aggregation, sync keys, and slot layout.
* `Cslib.Crypto.Protocols.UC.AuthGMWSubIn`, `AuthGMWSubOut`, `AuthGMWSubBackQ`,
  `AuthGMWSubBackR`, `AuthGMWSubState`, `authGMWSubFamily`: heterogeneous subroutine family.
* `Cslib.Crypto.Protocols.UC.AuthGMWPartyState`, `AuthGMWPubState`, `AuthGMWHybridState`,
  `AuthGMWNetQ`, `AuthGMWNetR`, `AuthGMWCompNetQ`, `AuthGMWCompNetR`, `AuthGMWRealQ`,
  `AuthGMWRealR`, `authGMWNetHandle`, `authGMWHybrid`, `authGMWProtocol`, `authGMWHybridBudget`,
  `authGMWProtocolBudget`, `authGMWHonestProbeEnv`: hybrid/composed protocol, budgets, and probe.

## Main results

* `Cslib.Crypto.Protocols.UC.xorFin_xor`, `xorFin_single`, `xorFin_eq_self_xor_xorPeers`,
  `xorFin_and_eq_diag_xor_cross`: additive Boolean XOR and `n`-party bilinear AND identities.
* `Cslib.Crypto.Protocols.UC.authGMWMultiCap_polynomiallyBounded`,
  `authGMWPairCap_polynomiallyBounded`, `mpGMWMultiSlot_lt`, `mpGMWPairSlot_lt`, `mpGMWMulId_lt`,
  `mpGMWMultiSlot_inj`, `mpGMWPairSlot_inj`, `mpGMWSpecIn_inBounds`, `mpGMWSpecAB_inBounds`,
  `mpGMWSpecBA_inBounds`, `mpGMWSpecPad_inBounds`: capacity closure, slot bounds, and injectivity.
* `Cslib.Crypto.Protocols.UC.authGMWSubFamily_polyBounded`, `authGMWHybrid_polyBounded`,
  `authGMWProtocol_polyBounded`: polynomial call-budget bounds.
* `Cslib.Crypto.Protocols.UC.closeEval_authGMWReal_party`, `closeEval_authGMWReal_routedParty`,
  `closeEval_authGMWReal_subNet_multiHCom`, `closeEval_authGMWReal_subNet_pairMul`,
  `closeEval_authGMWReal_net_abort`: closed single-step evaluation laws.
* `Cslib.Crypto.Protocols.UC.honestInputShares_correct`, `honestLinGateShares_correct`,
  `honestAndGateShares_correct`, `honestOpen_reconstruct_eq`, `honestSyncCheck_eq`,
  `eval_exec_authGMW_honestProbeEnv`: general `n`-party honest correctness and `UC.exec` witness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Boolean XOR aggregation over `Fin n` -/

/-- XOR of `f i` across all `i : Fin n` in canonical `List.finRange n` order. -/
@[expose] def xorFin {n : ℕ} (f : Fin n → Bool) : Bool :=
  (List.finRange n).foldl (fun acc i => acc ^^ f i) false

/-- XOR of `f j` across all peers `j : Fin n` distinct from `i`. -/
@[expose] def xorPeers {n : ℕ} (i : Fin n) (f : Fin n → Bool) : Bool :=
  ((List.finRange n).filter (· ≠ i)).foldl (fun acc j => acc ^^ f j) false

private theorem foldl_xor_init {α : Type*} (xs : List α) (f : α → Bool) (a : Bool) :
    xs.foldl (fun acc x => acc ^^ f x) a = (a ^^ xs.foldl (fun acc x => acc ^^ f x) false) := by
  induction xs generalizing a with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih, ih (f x)]
    cases a <;> cases f x <;> cases rest.foldl (fun acc y => acc ^^ f y) false <;> rfl

private theorem foldl_xor_congr {α : Type*} {xs : List α} {f g : α → Bool}
    (h : ∀ x ∈ xs, f x = g x) :
    xs.foldl (fun acc x => acc ^^ f x) false = xs.foldl (fun acc x => acc ^^ g x) false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init rest f, foldl_xor_init rest g, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem foldl_xor_xor {α : Type*} (xs : List α) (f g : α → Bool) :
    xs.foldl (fun acc x => acc ^^ (f x ^^ g x)) false =
      (xs.foldl (fun acc x => acc ^^ f x) false ^^ xs.foldl (fun acc x => acc ^^ g x) false) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init rest (fun y => f y ^^ g y), foldl_xor_init rest f, foldl_xor_init rest g, ih]
    cases f x <;> cases g x <;> cases rest.foldl (fun acc y => acc ^^ f y) false <;>
      cases rest.foldl (fun acc y => acc ^^ g y) false <;> rfl

private theorem foldl_xor_false {α : Type*} (xs : List α) :
    xs.foldl (fun acc (_ : α) => acc ^^ false) false = false := by
  induction xs with | nil => rfl | cons _ _ _ => simp [List.foldl_cons]

private theorem foldl_xor_filter {α : Type*} (xs : List α) (p : α → Bool) (f : α → Bool) :
    (xs.filter p).foldl (fun acc x => acc ^^ f x) false =
      xs.foldl (fun acc x => acc ^^ if p x then f x else false) false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [↓reduceIte, List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init (rest.filter p) f, foldl_xor_init rest, ih]

private theorem foldl_xor_and_right {α : Type*} (xs : List α) (f : α → Bool) (y : Bool) :
    (xs.foldl (fun acc x => acc ^^ f x) false && y) =
      xs.foldl (fun acc x => acc ^^ (f x && y)) false := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init rest f, foldl_xor_init rest (fun z => f z && y), ← ih]
    cases f x <;> cases rest.foldl (fun acc z => acc ^^ f z) false <;> cases y <;> rfl

private theorem foldl_xor_flatMap {α β : Type*} (xs : List α) (g : α → List β) (f : β → Bool) :
    (xs.flatMap g).foldl (fun acc y => acc ^^ f y) false =
      xs.foldl (fun acc x => acc ^^ (g x).foldl (fun a y => a ^^ f y) false) false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.foldl_cons, List.foldl_append]
    rw [foldl_xor_init (rest.flatMap g), foldl_xor_init rest, ih]
    simp only [Bool.false_xor]

private theorem foldl_xor_map {α β : Type*} (xs : List α) (g : α → β) (f : β → Bool) :
    (xs.map g).foldl (fun acc y => acc ^^ f y) false =
      xs.foldl (fun acc x => acc ^^ f (g x)) false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init (rest.map g) f, foldl_xor_init rest (fun z => f (g z)), ih]

private theorem foldl_xor_swap {α β : Type*} (xs : List α) (ys : List β) (f : α → β → Bool) :
    xs.foldl (fun acc x => acc ^^ ys.foldl (fun a y => a ^^ f x y) false) false =
      ys.foldl (fun acc y => acc ^^ xs.foldl (fun a x => a ^^ f x y) false) false := by
  induction xs with
  | nil => exact (foldl_xor_false ys).symm
  | cons x rest ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init rest, ih]
    refine (foldl_xor_xor ys (fun y => f x y)
      (fun y => rest.foldl (fun a z => a ^^ f z y) false)).symm.trans ?_
    exact foldl_xor_congr fun y _ => (foldl_xor_init rest (fun z => f z y) (f x y)).symm

/-- `xorFin` is additive under pointwise Boolean XOR. -/
theorem xorFin_xor {n : ℕ} (f g : Fin n → Bool) :
    xorFin (fun i => f i ^^ g i) = (xorFin f ^^ xorFin g) :=
  foldl_xor_xor (List.finRange n) f g

/-- `xorFin` of a single nonzero entry at `i₀` equals `b`. -/
theorem xorFin_single {n : ℕ} (i₀ : Fin n) (b : Bool) :
    xorFin (fun i => if i = i₀ then b else false) = b := by
  suffices h : ∀ {xs : List (Fin n)}, xs.Nodup → i₀ ∈ xs →
      xs.foldl (fun acc x => acc ^^ if x = i₀ then b else false) false = b from
    h (List.nodup_finRange n) (List.mem_finRange i₀)
  intro xs hnd ha
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init]
    by_cases hxa : x = i₀
    · subst hxa
      have hrest : rest.foldl (fun acc y => acc ^^ if y = x then b else false) false = false :=
        (foldl_xor_congr fun y hy => ite_eq_right fun (e : y = x) => hnd.1 (e ▸ hy)).trans
          (foldl_xor_false rest)
      rw [ite_eq_left rfl, hrest, Bool.xor_false]
    · have ha' : i₀ ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      rw [ite_eq_right hxa, ih hnd.2 ha', Bool.false_xor]

/-- `xorFin` splits into party `i₀`'s entry XORed with `xorPeers i₀`. -/
theorem xorFin_eq_self_xor_xorPeers {n : ℕ} (i₀ : Fin n) (f : Fin n → Bool) :
    xorFin f = (f i₀ ^^ xorPeers i₀ f) := by
  rw [xorPeers, foldl_xor_filter, ← xorFin_single i₀ (f i₀)]
  change xorFin f = (xorFin _ ^^ xorFin _)
  rw [← xorFin_xor]
  refine foldl_xor_congr fun j _ => ?_
  by_cases hj : j = i₀ <;> simp [hj]

private theorem xorFin_xorPeers_eq_pairList {n : ℕ} (g : Fin n → Fin n → Bool) :
    xorFin (fun i => xorPeers i (g i)) =
      (pairList n).foldl (fun acc p => acc ^^ (g p.1 p.2 ^^ g p.2 p.1)) false := by
  have hsplit : ∀ i : Fin n, xorPeers i (g i) =
      ((List.finRange n).foldl (fun acc j => acc ^^ if i < j then g i j else false) false ^^
        (List.finRange n).foldl (fun acc j => acc ^^ if j < i then g i j else false) false) := by
    intro i
    rw [xorPeers, foldl_xor_filter, ← foldl_xor_xor]
    refine foldl_xor_congr fun j _ => ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : j ≠ i := ne_of_gt hij
      have hng : ¬ j < i := not_lt.mpr (le_of_lt hij)
      simp [hne, hij, hng]
    · simp
    · have hne : j ≠ i := ne_of_lt hji
      have hnl : ¬ i < j := not_lt.mpr (le_of_lt hji)
      simp [hne, hji, hnl]
  have h1 : xorFin (fun i => xorPeers i (g i)) =
      (xorFin (fun i => (List.finRange n).foldl
          (fun acc j => acc ^^ if i < j then g i j else false) false) ^^
        xorFin (fun i => (List.finRange n).foldl
          (fun acc j => acc ^^ if j < i then g i j else false) false)) := by
    rw [← xorFin_xor]
    exact foldl_xor_congr fun i _ => hsplit i
  have hswap : xorFin (fun i => (List.finRange n).foldl
        (fun acc j => acc ^^ if j < i then g i j else false) false) =
      xorFin (fun i => (List.finRange n).foldl
        (fun acc j => acc ^^ if i < j then g j i else false) false) :=
    foldl_xor_swap (List.finRange n) (List.finRange n) (fun i j => if j < i then g i j else false)
  rw [h1, hswap, ← xorFin_xor]
  unfold pairList
  rw [foldl_xor_flatMap]
  refine foldl_xor_congr fun i _ => ?_
  rw [foldl_xor_map, foldl_xor_filter, ← foldl_xor_xor]
  refine foldl_xor_congr fun j _ => ?_
  by_cases hij : i < j <;> simp [hij]

/-- General `n`-party bilinear Boolean identity for additive-share multiplication: if each
unordered pair `(i, j)` with `i < j` holds cross-term shares `c i j ^^ c j i =
(a i && b j) ^^ (b i && a j)`, then the XOR of all parties' combined shares
`(a i && b i) ^^ xorPeers i (c i)` equals `(xorFin a && xorFin b)`. -/
theorem xorFin_and_eq_diag_xor_cross {n : ℕ} (a b : Fin n → Bool) (c : Fin n → Fin n → Bool)
    (hcross : ∀ i j : Fin n, i < j → (c i j ^^ c j i) = ((a i && b j) ^^ (b i && a j))) :
    xorFin (fun i => (a i && b i) ^^ xorPeers i (c i)) = (xorFin a && xorFin b) := by
  have hprod : (xorFin a && xorFin b) = xorFin (fun i => xorFin (fun j => a i && b j)) := by
    rw [xorFin, foldl_xor_and_right]
    refine foldl_xor_congr fun i _ => ?_
    rw [Bool.and_comm, xorFin, foldl_xor_and_right]
    exact foldl_xor_congr fun j _ => Bool.and_comm (b j) (a i)
  have hsplit : xorFin (fun i => xorFin (fun j => a i && b j)) =
      (xorFin (fun i => a i && b i) ^^ xorFin (fun i => xorPeers i (fun j => a i && b j))) := by
    rw [← xorFin_xor]
    exact foldl_xor_congr fun i _ => xorFin_eq_self_xor_xorPeers i (fun j => a i && b j)
  rw [xorFin_xor, hprod, hsplit, xorFin_xorPeers_eq_pairList c,
    xorFin_xorPeers_eq_pairList (fun i j => a i && b j)]
  congr 1
  refine foldl_xor_congr fun p hp => ?_
  have hlt : p.1 < p.2 := (mem_pairList_iff p).mp hp
  rw [hcross p.1 p.2 hlt, Bool.and_comm (b p.1) (a p.2)]

/-! ### Sync keys, capacities, and disjoint slot/session layout -/

/-- Slot families synchronized between `fMultiHCom n` and pairwise `fHComMul` banks. -/
inductive AuthGMWSyncKind : Type | share | locAnd | cross deriving DecidableEq, Repr

/-- Canonical index in `{0, 1, 2}` for `AuthGMWSyncKind`. -/
@[expose] def AuthGMWSyncKind.toNat : AuthGMWSyncKind → ℕ
  | .share => 0 | .locAnd => 1 | .cross => 2

/-- Identifier for one cross-functionality equality-check round proving `sender`'s committed bit
in `fMultiHCom n` equals its bit in pairwise `fHComMul({sender, verifier})`. -/
structure AuthGMWSyncKey (n : ℕ) : Type where
  /-- Committing party. -/
  sender : Fin n
  /-- Verifying peer (`verifier ≠ sender`). -/
  verifier : Fin n
  /-- Slot family being synchronized. -/
  kind : AuthGMWSyncKind
  /-- Logical wire ID `< cap κ`. -/
  wire : ℕ
  /-- Cut-and-choose repetition index `< κ + 1`. -/
  round : ℕ
  deriving DecidableEq, Repr

/-- Whether a sync key is in bounds for `(κ, c)` with distinct `verifier ≠ sender`. -/
@[expose] def AuthGMWSyncKey.valid {n : ℕ} (κ c : ℕ) (sk : AuthGMWSyncKey n) : Bool :=
  decide (sk.verifier ≠ sk.sender) && decide (sk.wire < c) && decide (sk.round < κ + 1)

/-- Per-wire slot roles in `fMultiHCom n`. -/
inductive AuthGMWMultiSlot (n : ℕ) : Type
  | share | locAnd | cross (peer : Fin n)
  | mask (verifier : Fin n) (kind : AuthGMWSyncKind) (round : ℕ)
  deriving DecidableEq, Repr

/-- Per-wire slot roles in pairwise `fHComMul`. -/
inductive AuthGMWPairSlot : Type
  | share | inShare | locAnd | mulAB | mulBA | cross
  | pad (rRole : Fin 2) | mask (kind : AuthGMWSyncKind) (round : ℕ)
  deriving DecidableEq, Repr

/-- Per-wire multiplication session roles in pairwise `fHComMul`. -/
inductive AuthGMWMulId : Type
  | input | ab | ba | pad (rRole : Fin 2)
  deriving DecidableEq, Repr

/-- Number of `fMultiHCom n` slots allocated per logical wire `w < cap κ`. -/
@[expose] def mpGMWMultiStride (n κ : ℕ) : ℕ := (n + 2) + 3 * n * (κ + 1)

/-- Dynamic `fMultiHCom n` slot capacity used by `authGMWProtocol n cap`. -/
@[expose] def authGMWMultiCap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℕ := mpGMWMultiStride n κ * cap κ

/-- `authGMWMultiCap n` preserves polynomial boundedness. -/
theorem authGMWMultiCap_polynomiallyBounded (n : ℕ) {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) : PolynomiallyBounded (authGMWMultiCap n cap) := by
  unfold authGMWMultiCap mpGMWMultiStride
  fun_prop

/-- Number of pairwise `fHComMul` slots allocated per logical wire `w < cap κ`. -/
@[expose] def mpGMWPairStride (κ : ℕ) : ℕ := 8 + 3 * (κ + 1)

/-- Dynamic pairwise `fHComMul` slot capacity used by `authGMWProtocol n cap`. -/
@[expose] def authGMWPairCap (cap : ℕ → ℕ) (κ : ℕ) : ℕ := 1 + mpGMWPairStride κ * cap κ

/-- `authGMWPairCap` preserves polynomial boundedness. -/
theorem authGMWPairCap_polynomiallyBounded {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    PolynomiallyBounded (authGMWPairCap cap) := by
  unfold authGMWPairCap mpGMWPairStride
  fun_prop

/-- Offset within one wire's `fMultiHCom n` slot block. -/
@[expose] def AuthGMWMultiSlot.offset {n : ℕ} (κ : ℕ) : AuthGMWMultiSlot n → ℕ
  | .share => 0 | .locAnd => 1 | .cross peer => 2 + peer.val
  | .mask v k t => (n + 2) + (v.val * 3 + k.toNat) * (κ + 1) + t

/-- Physical `fMultiHCom n` slot index for wire `w` and role `sl`. -/
@[expose] def mpGMWMultiSlot (n κ w : ℕ) (sl : AuthGMWMultiSlot n) : ℕ :=
  w * mpGMWMultiStride n κ + sl.offset κ

/-- Pairwise `fHComMul` zero slot storing each honest party's constant `false` bit. -/
@[expose] def mpGMWPairZero : ℕ := 0

/-- Offset within one wire's pairwise `fHComMul` slot block. -/
@[expose] def AuthGMWPairSlot.offset (κ : ℕ) : AuthGMWPairSlot → ℕ
  | .share => 0 | .inShare => 1 | .locAnd => 2 | .mulAB => 3 | .mulBA => 4 | .cross => 5
  | .pad rRole => 6 + rRole.val | .mask k t => 8 + k.toNat * (κ + 1) + t

/-- Physical pairwise `fHComMul` slot index for wire `w` and role `sl`. -/
@[expose] def mpGMWPairSlot (κ w : ℕ) (sl : AuthGMWPairSlot) : ℕ :=
  1 + w * mpGMWPairStride κ + sl.offset κ

/-- Physical pairwise `fHComMul` multiplication session ID for wire `w` and role `mid`. -/
@[expose] def mpGMWMulId (w : ℕ) : AuthGMWMulId → ℕ
  | .input => 5 * w | .ab => 5 * w + 1 | .ba => 5 * w + 2 | .pad rRole => 5 * w + 3 + rRole.val

/-- `fMultiHCom` data slot role targeted by sync parameters `(v, k)`. -/
@[expose] def AuthGMWSyncKind.multiSlot {n : ℕ} (v : Fin n) :
    AuthGMWSyncKind → AuthGMWMultiSlot n
  | .share => .share | .locAnd => .locAnd | .cross => .cross v

/-- Pairwise `fHComMul` data slot role targeted by sync kind `k`. -/
@[expose] def AuthGMWSyncKind.pairSlot : AuthGMWSyncKind → AuthGMWPairSlot
  | .share => .share | .locAnd => .locAnd | .cross => .cross

/-- `fMultiHCom` linear-opening list for sync challenge `c`. -/
@[expose] def mpGMWSyncCheckIds {n : ℕ} (κ w : ℕ) (v : Fin n) (k : AuthGMWSyncKind) (t : ℕ)
    (c : Bool) : List ℕ :=
  if c then [mpGMWMultiSlot n κ w (.mask v k t), mpGMWMultiSlot n κ w (k.multiSlot v)]
  else [mpGMWMultiSlot n κ w (.mask v k t)]

/-- Pairwise `fHComMul` linear-opening list for sync challenge `c`. -/
@[expose] def mpGMWPairCheckIds (κ w : ℕ) (k : AuthGMWSyncKind) (t : ℕ) (c : Bool) : List ℕ :=
  if c then [mpGMWPairSlot κ w (.mask k t), mpGMWPairSlot κ w k.pairSlot]
  else [mpGMWPairSlot κ w (.mask k t)]

/-- `fMultiHCom` linear-opening list verifying `share(w) = locAnd(w) ^^ ⊕_{j ≠ i} cross(w, j)`. -/
@[expose] def mpGMWLinAnd {n : ℕ} (κ w : ℕ) (i : Fin n) : List ℕ :=
  mpGMWMultiSlot n κ w .share :: mpGMWMultiSlot n κ w .locAnd ::
    ((List.finRange n).filter (· ≠ i)).map fun j => mpGMWMultiSlot n κ w (.cross j)

/-- Public `fMultiHCom` linear-opening check `(ids, expected)` for linear gates (`const`, `not`,
`xor`); returns `none` for `.input` and `.and`. -/
@[expose] def mpGMWGateOpen {n : ℕ} (κ : ℕ) (i : Fin n) (w : ℕ) :
    AuthGMWWireOp n → Option (List ℕ × Bool)
  | .input _ | .gate (.and _ _) => none
  | .gate (.const b) => some ([mpGMWMultiSlot n κ w .share], if i.val = 0 then b else false)
  | .gate (.not w₁) =>
    some ([mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ w₁ .share], decide (i.val = 0))
  | .gate (.xor w₁ w₂) =>
    some ([mpGMWMultiSlot n κ w .share, mpGMWMultiSlot n κ w₁ .share,
      mpGMWMultiSlot n κ w₂ .share], false)

/-- Local additive share computed by party `i` for a linear gate (`const`, `not`, `xor`). -/
@[expose] def mpGMWLocalShare {n : ℕ} (i : Fin n) (sh : ℕ → Bool) : AuthGMWGateOp → Bool
  | .const b => if i.val = 0 then b else false
  | .not w₁ => if i.val = 0 then !(sh w₁) else sh w₁
  | .xor w₁ w₂ => sh w₁ ^^ sh w₂
  | .and _ _ => false

/-- `MulSpec` for `0 × 0` input sharing of wire `w`. -/
@[expose] def mpGMWSpecIn (κ w : ℕ) : MulSpec :=
  ⟨mpGMWPairZero, mpGMWPairZero, mpGMWPairSlot κ w .inShare, mpGMWPairSlot κ w .inShare⟩

/-- `MulSpec` for cross-term `s_{w₁, p0} && s_{w₂, p1}` of AND gate `w`. -/
@[expose] def mpGMWSpecAB (κ w w₁ w₂ : ℕ) : MulSpec :=
  ⟨mpGMWPairSlot κ w₁ .share, mpGMWPairSlot κ w₂ .share,
    mpGMWPairSlot κ w .mulAB, mpGMWPairSlot κ w .mulAB⟩

/-- `MulSpec` for cross-term `s_{w₂, p0} && s_{w₁, p1}` of AND gate `w`. -/
@[expose] def mpGMWSpecBA (κ w w₁ w₂ : ℕ) : MulSpec :=
  ⟨mpGMWPairSlot κ w₂ .share, mpGMWPairSlot κ w₁ .share,
    mpGMWPairSlot κ w .mulBA, mpGMWPairSlot κ w .mulBA⟩

/-- `MulSpec` for `0 × 0` opening pad of `(w, rRole)`. -/
@[expose] def mpGMWSpecPad (κ w : ℕ) (rRole : Fin 2) : MulSpec :=
  ⟨mpGMWPairZero, mpGMWPairZero, mpGMWPairSlot κ w (.pad rRole), mpGMWPairSlot κ w (.pad rRole)⟩

/-- Pairwise `fHComMul` opening proving non-owner input share equals `inShare`. -/
@[expose] def mpGMWPairLinIn (κ w : ℕ) : List ℕ :=
  [mpGMWPairSlot κ w .share, mpGMWPairSlot κ w .inShare]

/-- Pairwise `fHComMul` opening proving `cross = mulAB ^^ mulBA`. -/
@[expose] def mpGMWPairLinCross (κ w : ℕ) : List ℕ :=
  [mpGMWPairSlot κ w .cross, mpGMWPairSlot κ w .mulAB, mpGMWPairSlot κ w .mulBA]

/-- Pairwise `fHComMul` opening carrying the padded share `share ^^ pad`. -/
@[expose] def mpGMWPairLinOpen (κ w : ℕ) (rRole : Fin 2) : List ℕ :=
  [mpGMWPairSlot κ w .share, mpGMWPairSlot κ w (.pad rRole)]

/-! ### Slot-bound and distinctness lemmas -/

/-- Validity predicate on `AuthGMWMultiSlot n` requiring mask rounds to lie below `κ + 1`. -/
@[expose] def AuthGMWMultiSlot.inBounds {n : ℕ} (κ : ℕ) : AuthGMWMultiSlot n → Prop
  | .mask _ _ t => t < κ + 1 | _ => True

/-- Validity predicate on `AuthGMWPairSlot` requiring mask rounds to lie below `κ + 1`. -/
@[expose] def AuthGMWPairSlot.inBounds (κ : ℕ) : AuthGMWPairSlot → Prop
  | .mask _ t => t < κ + 1 | _ => True

private theorem syncKind_toNat_lt (k : AuthGMWSyncKind) : k.toNat < 3 := by cases k <;> decide

private theorem multiSlot_offset_lt {n κ : ℕ} {sl : AuthGMWMultiSlot n} (hsl : sl.inBounds κ) :
    sl.offset κ < mpGMWMultiStride n κ := by
  cases sl with
  | share | locAnd =>
    simp only [AuthGMWMultiSlot.offset, mpGMWMultiStride]
    omega
  | cross peer =>
    have := peer.isLt
    simp only [AuthGMWMultiSlot.offset, mpGMWMultiStride]
    omega
  | mask v k t =>
    have hk := syncKind_toNat_lt k
    have hv := v.isLt
    have h2 := Nat.mul_add_lt_mul_of_lt_of_lt (show v.val * 3 + k.toNat < 3 * n by omega) hsl
    simp only [Nat.mul_comm (κ + 1)] at h2
    simp only [AuthGMWMultiSlot.offset, mpGMWMultiStride]
    omega

private theorem pairSlot_offset_lt {κ : ℕ} {sl : AuthGMWPairSlot} (hsl : sl.inBounds κ) :
    sl.offset κ < mpGMWPairStride κ := by
  cases sl with
  | share | inShare | locAnd | mulAB | mulBA | cross =>
    simp only [AuthGMWPairSlot.offset, mpGMWPairStride]
    omega
  | pad rRole =>
    have := rRole.isLt
    simp only [AuthGMWPairSlot.offset, mpGMWPairStride]
    omega
  | mask k t =>
    have h2 := Nat.mul_add_lt_mul_of_lt_of_lt (syncKind_toNat_lt k) hsl
    simp only [Nat.mul_comm (κ + 1)] at h2
    simp only [AuthGMWPairSlot.offset, mpGMWPairStride]
    omega

/-- Every valid `fMultiHCom` slot for `w < c` lies below `mpGMWMultiStride n κ * c`. -/
theorem mpGMWMultiSlot_lt {n κ c w : ℕ} {sl : AuthGMWMultiSlot n}
    (hw : w < c) (hsl : sl.inBounds κ) : mpGMWMultiSlot n κ w sl < mpGMWMultiStride n κ * c := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt hw (multiSlot_offset_lt hsl)
  simp only [mpGMWMultiSlot, Nat.mul_comm (mpGMWMultiStride n κ)] at h ⊢
  exact h

/-- Every valid pairwise `fHComMul` slot for `w < c` lies below `1 + mpGMWPairStride κ * c`. -/
theorem mpGMWPairSlot_lt {κ c w : ℕ} {sl : AuthGMWPairSlot}
    (hw : w < c) (hsl : sl.inBounds κ) : mpGMWPairSlot κ w sl < 1 + mpGMWPairStride κ * c := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt hw (pairSlot_offset_lt hsl)
  simp only [Nat.mul_comm (mpGMWPairStride κ)] at h
  unfold mpGMWPairSlot
  rw [Nat.mul_comm (mpGMWPairStride κ) c]
  omega

/-- Every pairwise multiplication session ID for `w < c` lies below `1 + mpGMWPairStride κ * c`. -/
theorem mpGMWMulId_lt {κ c w : ℕ} (hw : w < c) (mid : AuthGMWMulId) :
    mpGMWMulId w mid < 1 + mpGMWPairStride κ * c := by
  have hs : 5 ≤ mpGMWPairStride κ := by
    unfold mpGMWPairStride
    omega
  have hmul : 5 * (w + 1) ≤ mpGMWPairStride κ * c := Nat.mul_le_mul hs hw
  cases mid with
  | input | ab | ba =>
    simp only [mpGMWMulId]
    omega
  | pad rRole =>
    have := rRole.isLt
    simp only [mpGMWMulId]
    omega

private theorem mpGMWPairSlot_ne_of_offset {κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWPairSlot}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ) (hne : s₁.offset κ ≠ s₂.offset κ) :
    mpGMWPairSlot κ w₁ s₁ ≠ mpGMWPairSlot κ w₂ s₂ := fun h => by
  have heq : w₁ * mpGMWPairStride κ + s₁.offset κ = w₂ * mpGMWPairStride κ + s₂.offset κ := by
    unfold mpGMWPairSlot at h
    omega
  exact hne (Nat.mul_add_inj_right (pairSlot_offset_lt h1) (pairSlot_offset_lt h2) heq).2

/-- Equal valid `fMultiHCom` slots determine both the wire ID and intra-wire offset. -/
theorem mpGMWMultiSlot_inj {n κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWMultiSlot n}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ)
    (heq : mpGMWMultiSlot n κ w₁ s₁ = mpGMWMultiSlot n κ w₂ s₂) :
    w₁ = w₂ ∧ s₁.offset κ = s₂.offset κ :=
  Nat.mul_add_inj_right (multiSlot_offset_lt h1) (multiSlot_offset_lt h2) heq

/-- Equal valid pairwise `fHComMul` slots determine both the wire ID and intra-wire offset. -/
theorem mpGMWPairSlot_inj {κ w₁ w₂ : ℕ} {s₁ s₂ : AuthGMWPairSlot}
    (h1 : s₁.inBounds κ) (h2 : s₂.inBounds κ)
    (heq : mpGMWPairSlot κ w₁ s₁ = mpGMWPairSlot κ w₂ s₂) :
    w₁ = w₂ ∧ s₁.offset κ = s₂.offset κ := by
  have h : w₁ * mpGMWPairStride κ + s₁.offset κ = w₂ * mpGMWPairStride κ + s₂.offset κ := by
    unfold mpGMWPairSlot at heq
    omega
  exact Nat.mul_add_inj_right (pairSlot_offset_lt h1) (pairSlot_offset_lt h2) h

private theorem mpGMWPairSlot_ne_zero (κ w : ℕ) (sl : AuthGMWPairSlot) :
    mpGMWPairSlot κ w sl ≠ mpGMWPairZero := by
  unfold mpGMWPairSlot mpGMWPairZero
  omega

/-- `mpGMWSpecIn κ w` is in bounds for `1 + mpGMWPairStride κ * c` whenever `w < c`. -/
theorem mpGMWSpecIn_inBounds {κ c w : ℕ} (hw : w < c) :
    (mpGMWSpecIn κ w).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨Nat.add_pos_left Nat.zero_lt_one _, Nat.add_pos_left Nat.zero_lt_one _,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_zero κ w .inShare, mpGMWPairSlot_ne_zero κ w .inShare⟩

/-- `mpGMWSpecAB κ w w₁ w₂` is in bounds whenever `w, w₁, w₂ < c`. -/
theorem mpGMWSpecAB_inBounds {κ c w w₁ w₂ : ℕ} (hw : w < c) (h₁ : w₁ < c) (h₂ : w₂ < c) :
    (mpGMWSpecAB κ w w₁ w₂).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨mpGMWPairSlot_lt h₁ trivial, mpGMWPairSlot_lt h₂ trivial,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_of_offset trivial trivial (by simp [AuthGMWPairSlot.offset]),
    mpGMWPairSlot_ne_of_offset trivial trivial (by simp [AuthGMWPairSlot.offset])⟩

/-- `mpGMWSpecBA κ w w₁ w₂` is in bounds whenever `w, w₁, w₂ < c`. -/
theorem mpGMWSpecBA_inBounds {κ c w w₁ w₂ : ℕ} (hw : w < c) (h₁ : w₁ < c) (h₂ : w₂ < c) :
    (mpGMWSpecBA κ w w₁ w₂).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨mpGMWPairSlot_lt h₂ trivial, mpGMWPairSlot_lt h₁ trivial,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_of_offset trivial trivial (by simp [AuthGMWPairSlot.offset]),
    mpGMWPairSlot_ne_of_offset trivial trivial (by simp [AuthGMWPairSlot.offset])⟩

/-- `mpGMWSpecPad κ w rRole` is in bounds whenever `w < c`. -/
theorem mpGMWSpecPad_inBounds {κ c w : ℕ} (hw : w < c) (rRole : Fin 2) :
    (mpGMWSpecPad κ w rRole).inBounds (1 + mpGMWPairStride κ * c) = true :=
  decide_eq_true ⟨Nat.add_pos_left Nat.zero_lt_one _, Nat.add_pos_left Nat.zero_lt_one _,
    mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial,
    mpGMWPairSlot_ne_zero κ w (.pad rRole), mpGMWPairSlot_ne_zero κ w (.pad rRole)⟩

/-! ### Heterogeneous subroutine family (`fMultiHCom n` + pairwise `fHComMul`) -/

/-- Session-indexed party input types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubIn (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComInput n) (fun _ => HComMulInput)
/-- Session-indexed party output types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubOut (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComOutput n) (fun _ => HComMulOutput)
/-- Session-indexed backdoor query types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubBackQ (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (MultiHComBackdoor n) (fun _ => HComMulBackdoor)
/-- Session-indexed backdoor reply types of `authGMWSubFamily n cap`. -/
abbrev AuthGMWSubBackR (n : ℕ) : Fin (pairCount n + 1) → Type :=
  Fin.cases (Option (MultiHComOutput n)) (fun _ => HComMulBackR)

/-- Heterogeneous `(pairCount n + 1)`-session family combining `fMultiHCom n` (index `0`) with
pairwise embedded `fHComMul` instances (indices `e.succ`). -/
@[expose] def authGMWSubFamily (n : ℕ) (cap : ℕ → ℕ) :
    (j : Fin (pairCount n + 1)) →
      Protocol n (AuthGMWSubIn n j) (AuthGMWSubOut n j)
        (AuthGMWSubBackQ n j) (AuthGMWSubBackR n j) :=
  Fin.cases (fMultiHCom n (authGMWMultiCap n cap)).toProtocol fun e =>
    (fHComMul (authGMWPairCap cap)).toProtocol.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Subroutine session-router state of `authGMWProtocol n cap` at `(κ, C)`. -/
abbrev AuthGMWSubState (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) : Type :=
  (j : Fin (pairCount n + 1)) → (authGMWSubFamily n cap j κ C).State

/-- Every session in `authGMWSubFamily n cap` has constant polynomial call budget `1`. -/
theorem authGMWSubFamily_polyBounded (n : ℕ) (cap : ℕ → ℕ) (j : Fin (pairCount n + 1)) :
    (authGMWSubFamily n cap j).PolyBounded 1 := by
  refine Fin.cases ?_ ?_ j
  · exact (fMultiHCom_polyBounded n (authGMWMultiCap n cap)).mono fun κ => by
      simp only [Polynomial.eval_zero, Polynomial.eval_one]
      exact Nat.zero_le 1
  · intro e
    exact (fHComMul_polyBounded (authGMWPairCap cap)).embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-! ### Per-party state, public sync state, and network interface -/

/-- Local private state of one party in `authGMWHybrid n cap`. -/
@[ext]
structure AuthGMWPartyState (n : ℕ) : Type where
  /-- Write-once wire-defining command submitted by this party. -/
  wireCmd : ℕ → Option (AuthGMWWireOp n) := fun _ => none
  /-- Write-once input bit submitted by this party when it owns an input wire. -/
  inputVal : ℕ → Option Bool := fun _ => none
  /-- Monotone opening authorization votes indexed by `(wire, recipient)`. -/
  openVote : ℕ × Fin n → Bool := fun _ => false
  /-- Whether this party has committed `false` at `mpGMWPairZero` in all pairwise banks. -/
  zeroCommitted : Bool := false
  /-- Whether this party has started executing wire `w`. -/
  started : ℕ → Bool := fun _ => false
  /-- Whether this party has committed its additive share of wire `w`. -/
  shareCommitted : ℕ → Bool := fun _ => false
  /-- Local additive share for each wire with `shareCommitted w = true`. -/
  share : ℕ → Bool := fun _ => false
  /-- Local AND product `s_{w₁, i} && s_{w₂, i}` stored during AND gate `w`. -/
  locAnd : ℕ → Bool := fun _ => false
  /-- Combined cross-term share `u_{AB} ^^ u_{BA}` with each peer `j ≠ i` on AND gate `w`. -/
  crossShare : ℕ × Fin n → Bool := fun _ => false
  /-- Whether this party has committed its sync mask for `sk`. -/
  syncMaskCommitted : AuthGMWSyncKey n → Bool := fun _ => false
  /-- Random sync mask bit sampled for `sk`. -/
  syncMaskBit : AuthGMWSyncKey n → Bool := fun _ => false
  /-- Whether this party (as verifier) has verified sync round `sk`. -/
  syncVerified : AuthGMWSyncKey n → Bool := fun _ => false
  /-- Whether wire `w` has passed the synchronous readiness barrier. -/
  ready : ℕ → Bool := fun _ => false
  /-- Whether this party has requested the `0 × 0` opening pad(s) for `(w, r)`. -/
  openStarted : ℕ × Fin n → Bool := fun _ => false
  /-- Whether this party (as sender `≠ r`) has opened the padded share for `(w, r)`. -/
  openSent : ℕ × Fin n → Bool := fun _ => false
  /-- Reconstructed logical bit for each wire already opened to this party. -/
  opened : ℕ → Option Bool := fun _ => none
  /-- Sticky abort flag (already-ready wires and already-opened bits persist). -/
  aborted : Bool := false

/-- Public point-to-point sync challenge/response transcript of `authGMWHybrid n cap`. -/
@[ext]
structure AuthGMWPubState (n : ℕ) : Type where
  /-- Write-once challenge bit for sync round `sk`. -/
  syncChallenge : AuthGMWSyncKey n → Option Bool := fun _ => none
  /-- Write-once masked opening response for sync round `sk`. -/
  syncResponse : AuthGMWSyncKey n → Option Bool := fun _ => none

/-- Combined outer state of `authGMWHybrid n cap`. -/
@[ext]
structure AuthGMWHybridState (n : ℕ) : Type where
  /-- Per-party local states. -/
  party : Fin n → AuthGMWPartyState n := fun _ => {}
  /-- Public sync challenge/response messages. -/
  pub : AuthGMWPubState n := {}

/-- Update party `i`'s local state in `AuthGMWHybridState`. -/
@[expose] def AuthGMWHybridState.updParty {n : ℕ} (st : AuthGMWHybridState n) (i : Fin n)
    (p : AuthGMWPartyState n) : AuthGMWHybridState n :=
  { st with party := Function.update st.party i p }

/-- Pure local party-port transition of `authGMWHybrid n cap` for honest party `i`. -/
@[expose] def AuthGMWPartyState.onInput {n : ℕ} (c : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (p : AuthGMWPartyState n) : Option AuthGMWOutput × AuthGMWPartyState n :=
  match x with
  | .commitInput w owner b =>
    if w < c ∧ (p.wireCmd w).isNone then
      (none, { p with
        wireCmd := Function.update p.wireCmd w (some (.input owner))
        inputVal := if i = owner then Function.update p.inputVal w (some b) else p.inputVal })
    else (none, p)
  | .gate w g =>
    if w < c ∧ g.inBounds c ∧ (p.wireCmd w).isNone then
      (none, { p with wireCmd := Function.update p.wireCmd w (some (.gate g)) })
    else (none, p)
  | .openTo w r =>
    if w < c then (none, { p with openVote := Function.update p.openVote (w, r) true })
    else (none, p)
  | .queryWire w =>
    if w < c ∧ p.ready w then (some .wireReady, p)
    else if p.aborted then (some .aborted, p)
    else (none, p)
  | .queryOpen w =>
    if w < c ∧ (p.opened w).isSome then ((p.opened w).map .opened, p)
    else if p.aborted then (some .aborted, p)
    else (none, p)

/-- Outer network scheduling queries of `authGMWHybrid n cap`. -/
inductive AuthGMWNetQ (n : ℕ) : Type
  | initZero (i : Fin n)
  | startWire (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
  | finishInputShare (i : Fin n) (w : ℕ)
  | finishAndShare (i : Fin n) (w : ℕ)
  | syncCommitMask (sk : AuthGMWSyncKey n)
  | syncChallenge (sk : AuthGMWSyncKey n) (corruptBit : Bool)
  | syncRespond (sk : AuthGMWSyncKey n) (corruptBit : Bool)
  | syncVerify (sk : AuthGMWSyncKey n)
  | finalizeWire (w : ℕ) (op : AuthGMWWireOp n)
  | startOpen (i : Fin n) (w : ℕ) (recipient : Fin n)
  | sendOpen (sender : Fin n) (w : ℕ) (recipient : Fin n)
  | finalizeOpen (w : ℕ) (recipient : Fin n)
  | abort
  deriving DecidableEq, Repr

/-- Outer network replies of `authGMWHybrid n cap`: acknowledgement or public sync bit. -/
inductive AuthGMWNetR : Type | ack | pubBit (b : Option Bool) deriving DecidableEq, Repr

/-- Subroutine party-port oracle spec of `authGMWHybrid n cap`. -/
abbrev AuthGMWSubSpec (n : ℕ) :=
  hetMultiPartySpec (pairCount n + 1) n (AuthGMWSubIn n) (AuthGMWSubOut n)
/-- Composed network-query type of `authGMWProtocol n cap`. -/
abbrev AuthGMWCompNetQ (n : ℕ) : Type :=
  HetMultiNetQ (pairCount n + 1) (AuthGMWNetQ n)
    fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j)
/-- Composed network-reply type of `authGMWProtocol n cap`. -/
abbrev AuthGMWCompNetR (n : ℕ) : Type :=
  AuthGMWNetR ⊕ ((j : Fin (pairCount n + 1)) × RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j))
/-- Routed adversary-query type of `authGMWProtocol n cap` under `dummyAdversary`. -/
abbrev AuthGMWRealQ (n : ℕ) : Type := RoutedNetQ n (AuthGMWInput n) (AuthGMWCompNetQ n)
/-- Routed adversary-reply type of `authGMWProtocol n cap` under `dummyAdversary`. -/
abbrev AuthGMWRealR (n : ℕ) : Type := RoutedNetR AuthGMWOutput (AuthGMWCompNetR n)

/-! ### Hybrid protocol `authGMWHybrid` and composed protocol `authGMWProtocol` -/

private def qMH {n : ℕ} (i : Fin n) (x : MultiHComInput n) :
    ProbOracleComp (AuthGMWSubSpec n) (Option (MultiHComOutput n)) :=
  ProbOracleComp.query (spec := AuthGMWSubSpec n) ⟨0, i, x⟩

private def qPair {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : HComMulInput) :
    ProbOracleComp (AuthGMWSubSpec n) (Option HComMulOutput) :=
  ProbOracleComp.query (spec := AuthGMWSubSpec n) ⟨(findPair i j hne).succ, i, x⟩

private def forPeers {n : ℕ} (i : Fin n)
    (f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit) :
    ProbOracleComp (AuthGMWSubSpec n) Unit :=
  (List.finRange n).foldlM (fun _ j => if h : i ≠ j then f j h else pure ()) ()

private def qPairAllPeers {n : ℕ} (i : Fin n) (x : HComMulInput) :
    ProbOracleComp (AuthGMWSubSpec n) Unit :=
  forPeers i fun j h => do let _ ← qPair i j h x; pure ()

private def extractMulShare : Option HComMulOutput → Option Bool
  | some (.mulShare _ b) => some b | _ => none

private def extractPairOpened (ids : List ℕ) : Option HComMulOutput → Option Bool
  | some (.openedLin ids' b) => if ids' = ids then some b else none | _ => none

private def syncSlotReady {n : ℕ} (p : AuthGMWPartyState n) (w : ℕ) : AuthGMWSyncKind → Bool
  | .share => p.shareCommitted w
  | .locAnd => match p.wireCmd w with | some (.gate (.and _ _)) => p.started w | _ => false
  | .cross => match p.wireCmd w with | some (.gate (.and _ _)) => p.shareCommitted w | _ => false

private def syncLocalBit {n : ℕ} (p : AuthGMWPartyState n) (w : ℕ) (v : Fin n) :
    AuthGMWSyncKind → Bool
  | .share => p.share w | .locAnd => p.locAnd w | .cross => p.crossShare (w, v)

private def allSyncVerified {n : ℕ} (κ : ℕ) (p : AuthGMWPartyState n) (sender verifier : Fin n)
    (k : AuthGMWSyncKind) (w : ℕ) : Bool :=
  (List.range (κ + 1)).all fun t => p.syncVerified ⟨sender, verifier, k, w, t⟩

private def handleStartWire {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  let p := st.party i
  if decide (w < c) && !p.aborted && !p.started w && op.deps.all p.ready &&
      decide (p.wireCmd w = some op) then
    match op with
    | .input owner =>
      if p.zeroCommitted then
        if hio : i = owner then do
          qPairAllPeers i (.reqMul (mpGMWMulId w .input) (mpGMWSpecIn κ w))
          pure (.ack, st.updParty i { p with started := Function.update p.started w true })
        else do
          let _ ← qPair i owner hio (.reqMul (mpGMWMulId w .input) (mpGMWSpecIn κ w))
          pure (.ack, st.updParty i { p with started := Function.update p.started w true })
      else pure (.ack, st)
    | .gate (.and w₁ w₂) => do
      let loc := p.share w₁ && p.share w₂
      let _ ← qMH i (.commit (mpGMWMultiSlot n κ w .locAnd) loc)
      forPeers i fun j h => do
        let _ ← qPair i j h (.commit (mpGMWPairSlot κ w .locAnd) loc)
        let _ ← qPair i j h
          (.proveAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
            (mpGMWPairSlot κ w .locAnd))
        let _ ← qPair i j h (.reqMul (mpGMWMulId w .ab) (mpGMWSpecAB κ w w₁ w₂))
        let _ ← qPair i j h (.reqMul (mpGMWMulId w .ba) (mpGMWSpecBA κ w w₁ w₂))
        pure ()
      pure (.ack, st.updParty i { p with
        started := Function.update p.started w true
        locAnd := Function.update p.locAnd w loc })
    | .gate g => do
      let sh := mpGMWLocalShare i p.share g
      let _ ← qMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
      qPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
      let p' := { p with
        started := Function.update p.started w true
        shareCommitted := Function.update p.shareCommitted w true
        share := Function.update p.share w sh }
      match mpGMWGateOpen κ i w (.gate g) with
      | some (ids, _) => do
        let _ ← qMH i (.openLin ids)
        pure (.ack, st.updParty i p')
      | none => pure (.ack, st.updParty i p')
  else pure (.ack, st)

private def updSyncCh {n : ℕ} (st : AuthGMWHybridState n) (sk : AuthGMWSyncKey n) (b : Bool) :
    AuthGMWHybridState n :=
  let sc := Function.update st.pub.syncChallenge sk (some b)
  { st with pub := { st.pub with syncChallenge := sc } }

private def updSyncResp {n : ℕ} (st : AuthGMWHybridState n) (sk : AuthGMWSyncKey n) (b : Bool) :
    AuthGMWHybridState n :=
  let sr := Function.update st.pub.syncResponse sk (some b)
  { st with pub := { st.pub with syncResponse := sr } }

private def updShare {n : ℕ} (st : AuthGMWHybridState n) (i : Fin n) (w : ℕ) (sh : Bool) :
    AuthGMWHybridState n :=
  let p := st.party i
  st.updParty i { p with
    shareCommitted := Function.update p.shareCommitted w true
    share := Function.update p.share w sh }

private def handleFinishInput {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  let p := st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.input owner) =>
      if hio : i = owner then do
        let acc ← (List.finRange n).foldlM
          (fun (acc : Option Bool) j =>
            if h : i ≠ j then do
              let rm ← qPair i j h (.queryMul (mpGMWMulId w .input))
              pure (match acc, extractMulShare rm with
                | some a, some r => some (a ^^ r)
                | _, _ => none)
            else pure acc) (some false)
        match acc with
        | some maskXor => do
          let sh := (p.inputVal w).getD false ^^ maskXor
          let _ ← qMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
          qPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
          pure (.ack, updShare st i w sh)
        | none => pure (.ack, st)
      else do
        let rm ← qPair i owner hio (.queryMul (mpGMWMulId w .input))
        match extractMulShare rm with
        | some r => do
          let _ ← qMH i (.commit (mpGMWMultiSlot n κ w .share) r)
          qPairAllPeers i (.commit (mpGMWPairSlot κ w .share) r)
          let _ ← qPair i owner hio (.openLin (mpGMWPairLinIn κ w))
          pure (.ack, updShare st i w r)
        | none => pure (.ack, st)
    | _ => pure (.ack, st)
  else pure (.ack, st)

private def handleFinishAnd {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  let p := st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.gate (.and _ _)) => do
      let collected ← (List.finRange n).foldlM
        (fun (acc : Bool × (Fin n → Bool)) j =>
          if h : i ≠ j then do
            let r1 ← qPair i j h (.queryMul (mpGMWMulId w .ab))
            let r2 ← qPair i j h (.queryMul (mpGMWMulId w .ba))
            pure (match extractMulShare r1, extractMulShare r2 with
              | some u1, some u2 => (acc.1, Function.update acc.2 j (u1 ^^ u2))
              | _, _ => (false, acc.2))
          else pure acc) (true, fun _ => false)
      if collected.1 then do
        let cross := collected.2
        forPeers i fun j h => do
          let _ ← qMH i (.commit (mpGMWMultiSlot n κ w (.cross j)) (cross j))
          let _ ← qPair i j h (.commit (mpGMWPairSlot κ w .cross) (cross j))
          let _ ← qPair i j h (.openLin (mpGMWPairLinCross κ w))
          pure ()
        let sh := p.locAnd w ^^ xorPeers i cross
        let _ ← qMH i (.commit (mpGMWMultiSlot n κ w .share) sh)
        qPairAllPeers i (.commit (mpGMWPairSlot κ w .share) sh)
        let _ ← qMH i (.openLin (mpGMWLinAnd κ w i))
        let crossTbl := fun k : ℕ × Fin n => if k.1 = w then cross k.2 else p.crossShare k
        pure (.ack, st.updParty i { p with
          shareCommitted := Function.update p.shareCommitted w true
          share := Function.update p.share w sh
          crossShare := crossTbl })
      else pure (.ack, st)
    | _ => pure (.ack, st)
  else pure (.ack, st)

private def checkPeerWire {n : ℕ} (κ : ℕ) (i j : Fin n) (hne : i ≠ j) (p : AuthGMWPartyState n)
    (w : ℕ) (op : AuthGMWWireOp n) : ProbOracleComp (AuthGMWSubSpec n) Bool :=
  if !allSyncVerified κ p j i .share w then pure false
  else
    match op with
    | .input owner => do
      let rc ← qMH i (.queryCommit j (mpGMWMultiSlot n κ w .share))
      let okCom := decide (rc = some (.committed j (mpGMWMultiSlot n κ w .share)))
      if i = owner then do
        let ro ← qPair i j hne (.queryOpen (mpGMWPairLinIn κ w))
        pure (okCom && decide (ro = some (.openedLin (mpGMWPairLinIn κ w) false)))
      else pure okCom
    | .gate (.and w₁ w₂) =>
      if allSyncVerified κ p j i .locAnd w && allSyncVerified κ p j i .cross w then do
        let ra ← qPair i j hne
          (.queryAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
            (mpGMWPairSlot κ w .locAnd))
        let rx ← qPair i j hne (.queryOpen (mpGMWPairLinCross κ w))
        let rm ← qMH i (.queryOpen j (mpGMWLinAnd κ w j))
        pure (decide (ra = some (.andVerified (pairRoleOf j i) (mpGMWPairSlot κ w₁ .share)
            (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd))) &&
          decide (rx = some (.openedLin (mpGMWPairLinCross κ w) false)) &&
          decide (rm = some (.openedLin j (mpGMWLinAnd κ w j) false)))
      else pure false
    | .gate _ =>
      match mpGMWGateOpen κ j w op with
      | some (ids, exp) => do
        let ro ← qMH i (.queryOpen j ids)
        pure (decide (ro = some (.openedLin j ids exp)))
      | none => pure false

private def partyCanFinalize {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (p : AuthGMWPartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    ProbOracleComp (AuthGMWSubSpec n) Bool :=
  if i ∈ C then pure true
  else if decide (w < c) && !p.aborted && !p.ready w && p.shareCommitted w &&
      decide (p.wireCmd w = some op) then
    (List.finRange n).foldlM (fun ok j =>
      if h : i ≠ j then do let okj ← checkPeerWire κ i j h p w op; pure (ok && okj)
      else pure ok) true
  else pure false

private def handleSync {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  match q with
  | .syncCommitMask sk =>
    if hne : sk.sender ≠ sk.verifier then
      let p := st.party sk.sender
      if sk.sender ∉ C && sk.valid κ c && syncSlotReady p sk.wire sk.kind &&
          !p.syncMaskCommitted sk then do
        let r ← ProbOracleComp.sample unifBool
        let _ ← qMH sk.sender
          (.commit (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) r)
        let _ ← qPair sk.sender sk.verifier hne
          (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) r)
        pure (.ack, st.updParty sk.sender { p with
          syncMaskCommitted := Function.update p.syncMaskCommitted sk true
          syncMaskBit := Function.update p.syncMaskBit sk r })
      else pure (.ack, st)
    else pure (.ack, st)
  | .syncChallenge sk cCorrupt =>
    if hne : sk.verifier ≠ sk.sender then
      if sk.valid κ c && (st.pub.syncChallenge sk).isNone then
        if sk.verifier ∈ C then pure (.pubBit (some cCorrupt), updSyncCh st sk cCorrupt)
        else do
          let md := mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier)
          let mm := mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)
          let pd := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
          let pm := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
          let r1 ← qMH sk.verifier (.queryCommit sk.sender md)
          let r2 ← qMH sk.verifier (.queryCommit sk.sender mm)
          let r3 ← qPair sk.verifier sk.sender hne (.queryCommit pd)
          let r4 ← qPair sk.verifier sk.sender hne (.queryCommit pm)
          if decide (r1 = some (.committed sk.sender md)) &&
              decide (r2 = some (.committed sk.sender mm)) &&
              decide (r3 = some (.committed pd)) && decide (r4 = some (.committed pm)) then do
            let ch ← ProbOracleComp.sample unifBool
            pure (.pubBit (some ch), updSyncCh st sk ch)
          else pure (.pubBit none, st)
      else pure (.pubBit (st.pub.syncChallenge sk), st)
    else pure (.pubBit none, st)
  | .syncRespond sk zCorrupt =>
    if hne : sk.sender ≠ sk.verifier then
      if sk.valid κ c && (st.pub.syncResponse sk).isNone then
        match st.pub.syncChallenge sk with
        | some ch =>
          if sk.sender ∈ C then pure (.pubBit (some zCorrupt), updSyncResp st sk zCorrupt)
          else
            let p := st.party sk.sender
            if syncSlotReady p sk.wire sk.kind && p.syncMaskCommitted sk then do
              let _ ← qMH sk.sender
                (.openLin (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch))
              let _ ← qPair sk.sender sk.verifier hne
                (.openLin (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch))
              let z := p.syncMaskBit sk ^^ (ch && syncLocalBit p sk.wire sk.verifier sk.kind)
              pure (.pubBit (some z), updSyncResp st sk z)
            else pure (.pubBit none, st)
        | none => pure (.pubBit none, st)
      else pure (.pubBit (st.pub.syncResponse sk), st)
    else pure (.pubBit none, st)
  | .syncVerify sk =>
    if hne : sk.verifier ≠ sk.sender then
      let p := st.party sk.verifier
      if sk.verifier ∉ C && sk.valid κ c && !p.syncVerified sk then
        match st.pub.syncChallenge sk, st.pub.syncResponse sk with
        | some ch, some z => do
          let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
          let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
          let rm ← qMH sk.verifier (.queryOpen sk.sender mIds)
          let rp ← qPair sk.verifier sk.sender hne (.queryOpen pIds)
          if decide (rm = some (.openedLin sk.sender mIds z)) &&
              decide (rp = some (.openedLin pIds z)) then
            pure (.ack, st.updParty sk.verifier
              { p with syncVerified := Function.update p.syncVerified sk true })
          else pure (.ack, st)
        | _, _ => pure (.ack, st)
      else pure (.ack, st)
    else pure (.ack, st)
  | _ => pure (.ack, st)

/-- Outer network activation handler of `authGMWHybrid n cap` at `(κ, c)` and corruption set `C`. -/
def authGMWNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × AuthGMWHybridState n) :=
  match q with
  | .initZero i =>
    if i ∈ C then pure (.ack, st)
    else
      let p := st.party i
      if !p.zeroCommitted then do
        qPairAllPeers i (.commit mpGMWPairZero false)
        pure (.ack, st.updParty i { p with zeroCommitted := true })
      else pure (.ack, st)
  | .startWire i w op => if i ∈ C then pure (.ack, st) else handleStartWire κ c i w op st
  | .finishInputShare i w => if i ∈ C then pure (.ack, st) else handleFinishInput κ c i w st
  | .finishAndShare i w => if i ∈ C then pure (.ack, st) else handleFinishAnd κ c i w st
  | .syncCommitMask _ | .syncChallenge _ _ | .syncRespond _ _ | .syncVerify _ =>
    handleSync κ c C q st
  | .finalizeWire w op => do
    let ok ← (List.finRange n).foldlM (fun ok i => do
      let oki ← partyCanFinalize κ c C i (st.party i) w op
      pure (ok && oki)) true
    pure (.ack, if ok then
      { st with party := fun i =>
        if i ∈ C then st.party i
        else { st.party i with ready := Function.update (st.party i).ready w true } } else st)
  | .startOpen i w r =>
    if i ∈ C then pure (.ack, st)
    else
      let p := st.party i
      let st' := st.updParty i { p with openStarted := Function.update p.openStarted (w, r) true }
      if decide (w < c) && !p.aborted && p.ready w && p.zeroCommitted &&
          p.openVote (w, r) && !p.openStarted (w, r) then
        if hir : i = r then do
          forPeers i fun j h => do
            let rRole := pairRoleOf r j
            let _ ← qPair i j h (.reqMul (mpGMWMulId w (.pad rRole)) (mpGMWSpecPad κ w rRole))
            pure ()
          pure (.ack, st')
        else do
          let rRole := pairRoleOf r i
          let _ ← qPair i r hir (.reqMul (mpGMWMulId w (.pad rRole)) (mpGMWSpecPad κ w rRole))
          pure (.ack, st')
      else pure (.ack, st)
  | .sendOpen sender w r =>
    if hne : sender ≠ r then
      if sender ∈ C then pure (.ack, st)
      else
        let p := st.party sender
        if decide (w < c) && !p.aborted && p.openStarted (w, r) && !p.openSent (w, r) then do
          let rRole := pairRoleOf r sender
          let rm ← qPair sender r hne (.queryMul (mpGMWMulId w (.pad rRole)))
          match extractMulShare rm with
          | some _ => do
            let _ ← qPair sender r hne (.openLin (mpGMWPairLinOpen κ w rRole))
            pure (.ack, st.updParty sender { p with
              openSent := Function.update p.openSent (w, r) true })
          | none => pure (.ack, st)
        else pure (.ack, st)
    else pure (.ack, st)
  | .finalizeOpen w r =>
    if r ∈ C then pure (.ack, st)
    else
      let p := st.party r
      if decide (w < c) && !p.aborted && p.openStarted (w, r) && (p.opened w).isNone then do
        let acc ← (List.finRange n).foldlM (fun (acc : Option Bool) j =>
          if h : r ≠ j then do
            let rRole := pairRoleOf r j
            let rm ← qPair r j h (.queryMul (mpGMWMulId w (.pad rRole)))
            let ro ← qPair r j h (.queryOpen (mpGMWPairLinOpen κ w rRole))
            pure (match acc, extractMulShare rm,
                extractPairOpened (mpGMWPairLinOpen κ w rRole) ro with
              | some a, some pad, some d => some (a ^^ (d ^^ pad))
              | _, _, _ => none)
          else pure acc) (some false)
        match acc with
        | some peerXor =>
          pure (.ack, st.updParty r { p with
            opened := Function.update p.opened w (some (p.share w ^^ peerXor)) })
        | none => pure (.ack, st)
      else pure (.ack, st)
  | .abort =>
    pure (.ack, { st with party := fun i =>
      if i ∈ C then st.party i else { st.party i with aborted := true } })

/-- General `n`-party heterogeneous hybrid protocol targeting `fAuthGMW n cap` from `fMultiHCom n`
and `pairCount n` pairwise `fHComMul` sessions. -/
@[expose] def authGMWHybrid (n : ℕ) (cap : ℕ → ℕ) :
    HetMultiHybridProtocol (pairCount n + 1) n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWNetQ n) AuthGMWNetR (AuthGMWSubIn n) (AuthGMWSubOut n) := fun κ C => {
  State := AuthGMWHybridState n
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else
        let res := (st.party i).onInput (cap κ) i x
        pure (res.1, st.updParty i res.2)
    | .inr q => authGMWNetHandle κ (cap κ) C q }

/-- General `n`-party protocol composing `authGMWHybrid n cap` with `fMultiHCom n` and pairwise
embedded `fHComMul` sessions via `composeHetFamily`. -/
@[expose] def authGMWProtocol (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (AuthGMWInput n) AuthGMWOutput (AuthGMWCompNetQ n) (AuthGMWCompNetR n) :=
  composeHetFamily (authGMWHybrid n cap) (authGMWSubFamily n cap)

/-! ### Explicit call-budget bounds -/

/-- Per-activation call budget of `authGMWHybrid n cap` (constant in `κ`, quadratic in `n`). -/
@[expose] def authGMWHybridBudget (n : ℕ) : ℕ := 3 * n * n + 6 * n + 5

/-- Per-activation call budget of `authGMWProtocol n cap` (constant in `κ`, polynomial in `n`). -/
@[expose] def authGMWProtocolBudget (n : ℕ) : ℕ :=
  (authGMWHybridBudget n + 1) * (pairCount n + 2) + (pairCount n + 1)

private theorem qb_qMH {n : ℕ} (i : Fin n) (x : MultiHComInput n) :
    OracleComp.IsQueryBounded (qMH i x) 1 :=
  OracleComp.IsCostBounded.query (spec := probOracleSpec (AuthGMWSubSpec n)) (cost := fun _ => 1)
    (Sum.inr ⟨0, i, x⟩)

private theorem qb_qPair {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : HComMulInput) :
    OracleComp.IsQueryBounded (qPair i j hne x) 1 :=
  OracleComp.IsCostBounded.query (spec := probOracleSpec (AuthGMWSubSpec n)) (cost := fun _ => 1)
    (Sum.inr ⟨(findPair i j hne).succ, i, x⟩)

private theorem qb_foldlM_fin {n k : ℕ} {β : Type}
    (f : β → Fin n → ProbOracleComp (AuthGMWSubSpec n) β)
    (hf : ∀ b j, OracleComp.IsQueryBounded (f b j) k) (b0 : β) :
    OracleComp.IsQueryBounded ((List.finRange n).foldlM f b0) (n * k) := by
  simpa only [List.length_finRange] using OracleComp.IsCostBounded.foldlM hf b0 (List.finRange n)

private theorem qb_forPeers {n k : ℕ} (i : Fin n)
    (f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit)
    (hf : ∀ j (h : i ≠ j), OracleComp.IsQueryBounded (f j h) k) :
    OracleComp.IsQueryBounded (forPeers i f) (n * k) :=
  qb_foldlM_fin _ (fun _ j => by split_ifs with h <;> [exact hf j h; exact .pure _ k]) ()

private theorem qb_qPairAllPeers {n : ℕ} (i : Fin n) (x : HComMulInput) :
    OracleComp.IsQueryBounded (qPairAllPeers i x) n := by
  simpa only [qPairAllPeers, Nat.mul_one] using
    qb_forPeers i _ fun j h => (qb_qPair i j h x).bind_pure

private theorem qb_handleStartWire {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (handleStartWire κ c i w op st) (4 * n + 2) := by
  unfold handleStartWire
  by_cases hg : (decide (w < c) && !(st.party i).aborted && !(st.party i).started w &&
      op.deps.all (st.party i).ready && decide ((st.party i).wireCmd w = some op)) = true
  · rw [ite_eq_left hg]
    cases op with
    | input owner =>
      dsimp only
      by_cases hz : (st.party i).zeroCommitted = true
      · rw [ite_eq_left hz]
        by_cases hio : i = owner
        · rw [dite_eq_left hio]
          exact (qb_qPairAllPeers i _).bind_pure.mono (by omega)
        · rw [dite_eq_right hio]
          exact (qb_qPair i owner hio _).bind_pure.mono (by omega)
      · rw [ite_eq_right hz]
        exact .pure _ (4 * n + 2)
    | gate g =>
      cases g with
      | and w₁ w₂ =>
        refine ((qb_qMH i _).bind (m := 4 * n) fun _ => ?_).mono (by omega)
        exact ((qb_forPeers (k := 4) i _ fun j h =>
          ((qb_qPair i j h _).bind (m := 3) fun _ => (qb_qPair i j h _).bind (m := 2) fun _ =>
            (qb_qPair i j h _).bind (m := 1) fun _ =>
              (qb_qPair i j h _).bind_pure).mono (by omega)).bind_pure).mono (by omega)
      | const _ | not _ | xor _ _ =>
        exact ((qb_qMH i _).bind fun _ =>
          (qb_qPairAllPeers i _).bind fun _ => (qb_qMH i _).bind_pure).mono (by omega)
  · rw [ite_eq_right hg]
    exact .pure _ (4 * n + 2)

private theorem qb_handleFinishInput {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (handleFinishInput κ c i w st) (2 * n + 2) := by
  dsimp only [handleFinishInput]
  split_ifs
  · rcases (st.party i).wireCmd w with _ | (_ | _)
    · exact .pure _ (2 * n + 2)
    · rename_i owner
      dsimp only
      split_ifs with hio
      · refine ((qb_foldlM_fin (k := 1) _ (fun _ j => by
            split_ifs with h <;> [exact (qb_qPair i j h _).bind_pure; exact .pure _ 1])
            (some false)).bind (m := n + 1) fun acc => ?_).mono (by omega)
        cases acc with
        | none => exact .pure _ (n + 1)
        | some _ =>
          exact ((qb_qMH i _).bind fun _ => (qb_qPairAllPeers i _).bind_pure).mono (by omega)
      · refine ((qb_qPair i owner hio _).bind (m := n + 2) fun rm => ?_).mono (by omega)
        cases extractMulShare rm with
        | none => exact .pure _ (n + 2)
        | some _ =>
          exact ((qb_qMH i _).bind fun _ => (qb_qPairAllPeers i _).bind fun _ =>
            (qb_qPair i owner hio _).bind_pure).mono (by omega)
    · exact .pure _ (2 * n + 2)
  · exact .pure _ (2 * n + 2)

private theorem qb_handleFinishAnd {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (handleFinishAnd κ c i w st) (6 * n + 2) := by
  dsimp only [handleFinishAnd]
  split_ifs
  · rcases (st.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
    all_goals try exact .pure _ (6 * n + 2)
    refine ((qb_foldlM_fin (k := 2) _ (fun _ j => by
        split_ifs with h
        · exact ((qb_qPair i j h _).bind (m := 1) fun _ =>
            (qb_qPair i j h _).bind_pure).mono (by omega)
        · exact .pure _ 2) (true, fun _ => false)).bind (m := 4 * n + 2) fun collected =>
        ?_).mono (by omega)
    split_ifs
    · refine ((qb_forPeers (k := 3) i _ fun j h =>
          ((qb_qMH i _).bind (m := 2) fun _ => (qb_qPair i j h _).bind (m := 1) fun _ =>
            (qb_qPair i j h _).bind_pure).mono (by omega)).bind (m := n + 2) fun _ => ?_).mono
          (by omega)
      exact ((qb_qMH i _).bind fun _ => (qb_qPairAllPeers i _).bind fun _ =>
        (qb_qMH i _).bind_pure).mono (by omega)
    · exact .pure _ (4 * n + 2)
  · exact .pure _ (6 * n + 2)

private theorem qb_checkPeerWire {n : ℕ} (κ : ℕ) (i j : Fin n) (hne : i ≠ j)
    (p : AuthGMWPartyState n) (w : ℕ) (op : AuthGMWWireOp n) :
    OracleComp.IsQueryBounded (checkPeerWire κ i j hne p w op) 3 := by
  unfold checkPeerWire
  by_cases hs : (!allSyncVerified κ p j i .share w) = true
  · rw [ite_eq_left hs]
    exact .pure _ 3
  · rw [ite_eq_right hs]
    cases op with
    | input owner =>
      refine ((qb_qMH i _).bind (m := 1) fun _ => ?_).mono (by omega)
      split_ifs <;> [exact (qb_qPair i j hne _).bind_pure; exact .pure _ 1]
    | gate g =>
      cases g with
      | and _ _ =>
        dsimp only
        split_ifs
        · exact ((qb_qPair i j hne _).bind (m := 2) fun _ =>
            (qb_qPair i j hne _).bind (m := 1) fun _ => (qb_qMH i _).bind_pure).mono (by omega)
        · exact .pure _ 3
      | const _ | not _ | xor _ _ => exact (qb_qMH i _).bind_pure.mono (by omega)

private theorem qb_handleSync {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (handleSync κ c C q st) 5 := by
  cases q with
  | syncCommitMask sk =>
    dsimp only [handleSync]
    split_ifs with hne
    · exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 2) fun _ =>
        (qb_qMH sk.sender _).bind (m := 1) fun _ =>
          (qb_qPair sk.sender sk.verifier hne _).bind_pure).mono (by omega)
    all_goals exact .pure _ 5
  | syncChallenge sk _ =>
    dsimp only [handleSync]
    split_ifs with hne
    all_goals try exact .pure _ 5
    refine ((qb_qMH sk.verifier _).bind (m := 4) fun _ =>
      (qb_qMH sk.verifier _).bind (m := 3) fun _ =>
        (qb_qPair sk.verifier sk.sender hne _).bind (m := 2) fun _ =>
          (qb_qPair sk.verifier sk.sender hne _).bind (m := 1) fun _ => ?_).mono (by omega)
    split_ifs
    · exact (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind_pure
    · exact .pure _ 1
  | syncRespond sk _ =>
    dsimp only [handleSync]
    by_cases hne : sk.sender ≠ sk.verifier
    · rw [dite_eq_left hne]
      by_cases hv : (sk.valid κ c && (st.pub.syncResponse sk).isNone) = true
      · rw [ite_eq_left hv]
        cases st.pub.syncChallenge sk with
        | none => exact .pure _ 5
        | some _ =>
          dsimp only
          by_cases hs : sk.sender ∈ C
          · rw [ite_eq_left hs]
            exact .pure _ 5
          · rw [ite_eq_right hs]
            split_ifs
            · exact ((qb_qMH sk.sender _).bind (m := 1) fun _ =>
                (qb_qPair sk.sender sk.verifier hne _).bind_pure).mono (by omega)
            · exact .pure _ 5
      · rw [ite_eq_right hv]
        exact .pure _ 5
    · rw [dite_eq_right hne]
      exact .pure _ 5
  | syncVerify sk =>
    dsimp only [handleSync]
    split_ifs with hne
    all_goals try exact .pure _ 5
    cases st.pub.syncChallenge sk <;> cases st.pub.syncResponse sk
    all_goals dsimp only
    all_goals try exact .pure _ 5
    refine ((qb_qMH sk.verifier _).bind (m := 1) fun _ =>
      (qb_qPair sk.verifier sk.sender hne _).bind (m := 0) fun _ => ?_).mono (by omega)
    split_ifs <;> exact .pure _ 0
  | _ => exact .pure _ 5

private theorem qb_finalizeWire {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ)
    (op : AuthGMWWireOp n) (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWNetHandle κ c C (.finalizeWire w op) st)
      (authGMWHybridBudget n) := by
  dsimp only [authGMWNetHandle]
  have hp : ∀ i : Fin n, OracleComp.IsQueryBounded
      (partyCanFinalize κ c C i (st.party i) w op) (3 * n) := fun i => by
    dsimp only [partyCanFinalize]
    split_ifs
    · exact .pure _ (3 * n)
    · exact (qb_foldlM_fin (k := 3) _ (fun _ j => by
        split_ifs with h <;> [exact (qb_checkPeerWire κ i j h ..).bind_pure; exact .pure _ 3])
        true).mono (Nat.le_of_eq (Nat.mul_comm n 3))
    · exact .pure _ (3 * n)
  have hle : n * (3 * n) ≤ authGMWHybridBudget n := by
    have hmul : n * (3 * n) = 3 * n * n := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    unfold authGMWHybridBudget
    omega
  exact (qb_foldlM_fin (k := 3 * n) _ (fun _ i => (hp i).bind_pure) true).bind_pure.mono hle

private theorem qb_finalizeOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (w : ℕ) (r : Fin n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWNetHandle κ c C (.finalizeOpen w r) st)
      (authGMWHybridBudget n) := by
  dsimp only [authGMWNetHandle]
  split_ifs
  all_goals try exact .pure _ _
  have hle : n * 2 + 0 ≤ authGMWHybridBudget n := by
    unfold authGMWHybridBudget
    omega
  refine ((qb_foldlM_fin (k := 2) _ (fun _ j => by
      split_ifs with h
      · exact ((qb_qPair r j h _).bind (m := 1) fun _ =>
          (qb_qPair r j h _).bind_pure).mono (by omega)
      · exact .pure _ 2) (some false)).bind (m := 0) fun acc => ?_).mono hle
  cases acc <;> exact .pure _ 0

private theorem qb_authGMWNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (st : AuthGMWHybridState n) :
    OracleComp.IsQueryBounded (authGMWNetHandle κ c C q st) (authGMWHybridBudget n) := by
  have hb : ∀ k, k ≤ 3 * n * n + 6 * n + 5 → k ≤ authGMWHybridBudget n := fun _ h => h
  cases q with
  | abort => exact .pure _ _
  | initZero i =>
    dsimp only [authGMWNetHandle]
    split_ifs
    · exact .pure _ _
    · exact (qb_qPairAllPeers i _).bind_pure.mono (hb _ (by omega))
    · exact .pure _ _
  | startWire i w op =>
    dsimp only [authGMWNetHandle]
    split_ifs <;> [exact .pure _ _; exact (qb_handleStartWire κ c i w op st).mono (hb _ (by omega))]
  | finishInputShare i w =>
    dsimp only [authGMWNetHandle]
    split_ifs <;> [exact .pure _ _; exact (qb_handleFinishInput κ c i w st).mono (hb _ (by omega))]
  | finishAndShare i w =>
    dsimp only [authGMWNetHandle]
    split_ifs <;> [exact .pure _ _; exact (qb_handleFinishAnd κ c i w st).mono (hb _ (by omega))]
  | syncCommitMask sk => exact (qb_handleSync κ c C (.syncCommitMask sk) st).mono (hb _ (by omega))
  | syncChallenge sk cb =>
    exact (qb_handleSync κ c C (.syncChallenge sk cb) st).mono (hb _ (by omega))
  | syncRespond sk cb => exact (qb_handleSync κ c C (.syncRespond sk cb) st).mono (hb _ (by omega))
  | syncVerify sk => exact (qb_handleSync κ c C (.syncVerify sk) st).mono (hb _ (by omega))
  | finalizeWire w op => exact qb_finalizeWire κ c C w op st
  | startOpen i w r =>
    dsimp only [authGMWNetHandle]
    by_cases hi : i ∈ C
    · rw [ite_eq_left hi]
      exact .pure _ _
    · rw [ite_eq_right hi]
      split_ifs with _ hir
      · exact (qb_forPeers (k := 1) i _ fun j h => (qb_qPair i j h _).bind_pure).bind_pure.mono
          (hb _ (by omega))
      · exact (qb_qPair i r hir _).bind_pure.mono (hb _ (by omega))
      · exact .pure _ _
  | sendOpen sender w r =>
    dsimp only [authGMWNetHandle]
    split_ifs with hne
    all_goals try exact .pure _ _
    refine ((qb_qPair sender r hne _).bind (m := 1) fun rm => ?_).mono (hb _ (by omega))
    cases extractMulShare rm with
    | none => exact .pure _ 1
    | some _ => exact (qb_qPair sender r hne _).bind_pure
  | finalizeOpen w r => exact qb_finalizeOpen κ c C w r st

/-- `authGMWHybrid n cap` makes at most `authGMWHybridBudget n` calls per activation (constant in
`κ` and independent of `cap`). -/
theorem authGMWHybrid_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWHybrid n cap).PolyBounded (Polynomial.C (authGMWHybridBudget n)) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨.pure _ (authGMWHybridBudget n), fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · dsimp only [authGMWHybrid, StateT.run]
    split_ifs <;> exact .pure _ (authGMWHybridBudget n)
  · exact qb_authGMWNetHandle κ (cap κ) C q st

/-- `authGMWProtocol n cap` has constant-in-`κ` polynomial call budget `authGMWProtocolBudget n`. -/
theorem authGMWProtocol_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (authGMWProtocol n cap).PolyBounded (Polynomial.C (authGMWProtocolBudget n)) := by
  have h := composeHetFamily_polyBounded (authGMWHybrid_polyBounded n cap)
    (authGMWSubFamily_polyBounded n cap)
  refine h.mono fun κ => ?_
  simp only [authGMWProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  rw [Nat.mul_one]
  have h2 : pairCount n + 1 + 1 = pairCount n + 2 := by omega
  rw [h2]

/-! ### Closed single-step evaluation laws -/

private abbrev authGMWWrap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  pkgMultiHybridWrap
    (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (hetReplyPkg (pairCount n + 1) (AuthGMWSubOut n) (AuthGMWSubBackR n)).inj
    (authGMWHybrid n cap κ C)

private theorem liftHetMultiParty_pure' {n : ℕ} {α : Type} (a : α) :
    liftHetMultiParty (m := pairCount n + 1) (n := n)
      (SubIn := AuthGMWSubIn n) (SubOut := AuthGMWSubOut n)
      (NQ := fun j => RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
      (NR := fun j => RoutedNetR (AuthGMWSubOut n j) (AuthGMWSubBackR n j))
      (pure a) = pure a :=
  OracleComp.interpret_pure _ a

private theorem closeEval_authGMWProtocol_inl (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((authGMWProtocol n cap κ C).handle (.inl (i, x))).run (st, sub)) =
      if i ∈ C then PMF.pure (none, (st, sub))
      else
        let res := (st.party i).onInput (cap κ) i x
        PMF.pure (res.1, (st.updParty i res.2, sub)) := by
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  let subR : R.State := sub
  refine (Machine.closeEval_comp_handle (authGMWWrap n cap κ C) R
    (Sum.inl (i, x)) st subR).trans ?_
  dsimp only [authGMWWrap, pkgMultiHybridWrap, authGMWHybrid, StateT.run]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  all_goals
    change (Machine.closeEval (R.runFrom (liftHetMultiParty (pure _)) subR)).map _ = _
    rw [liftHetMultiParty_pure', Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on a party-port
input. -/
theorem closeEval_authGMWReal_party (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inl (i, x))).run (st, sub)) =
      if i ∈ C then PMF.pure (none, (st, sub))
      else
        let res := (st.party i).onInput (cap κ) i x
        PMF.pure (res.1, (st.updParty i res.2, sub)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter]
    exact Machine.closeEval_pure (none, (st, sub))
  · simp only [corruptRouter, hi, ↓reduceIte]
    exact (closeEval_authGMWProtocol_inl n cap κ C i x st sub).trans (ite_eq_right hi)

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on an
adversary-routed party input: always returns `.inl none` without changing state. -/
theorem closeEval_authGMWReal_routedParty (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : AuthGMWInput n) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inl (i, x)))).run (st, sub)) =
      PMF.pure (.inl none, (st, sub)) := by
  by_cases hi : i ∈ C
  · refine (closeEval_corruptRouter_inr_inl_mem C (authGMWProtocol n cap κ C) hi x
      (st, sub)).trans ?_
    exact (congrArg (PMF.map _) ((closeEval_authGMWProtocol_inl n cap κ C i x st sub).trans
      (ite_eq_left hi))).trans (PMF.pure_map _ _)
  · exact closeEval_corruptRouter_inr_inl_notMem C (authGMWProtocol n cap κ C) hi _ _

private theorem closeEval_authGMWReal_subNet_gen {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (j : Fin (pairCount n + 1)) (subQ : RoutedNetQ n (AuthGMWSubIn n j) (AuthGMWSubBackQ n j))
    (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.sub j subQ)))).run (st, sub)) =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inr subQ)).run (sub j))).map
          fun (r, sj') => (.inr (.inr ⟨j, r⟩), (st, Function.update sub j sj')) := by
  let R := hetSessionRouter C fun m => authGMWSubFamily n cap m κ C
  let subR : R.State := sub
  refine (closeEval_corruptRouter_inr_inr C (authGMWProtocol n cap κ C) (.sub j subQ)
    (st, sub)).trans ?_
  refine (congrArg (PMF.map _) (Machine.closeEval_comp_handle (authGMWWrap n cap κ C) R
    (Sum.inr (.sub j subQ)) st subR)).trans ?_
  have hrun : Machine.closeEval (R.runFrom (((authGMWWrap n cap κ C).handle
      (Sum.inr (.sub j subQ))).run st) subR) =
      (Machine.closeEval (((corruptRouter C (authGMWSubFamily n cap j κ C)).handle
        (.inr subQ)).run (sub j))).map
          fun (r, sj') => ((Sum.inr ⟨j, r⟩, st), Function.update sub j sj') := by
    change Machine.closeEval (R.runFrom
      ((fun r => (Sum.inr (Sigma.mk (β := fun m => RoutedNetR (AuthGMWSubOut n m)
          (AuthGMWSubBackR n m)) j r), st)) <$>
        ProbOracleComp.query
          (spec := hetSessionSpec n (AuthGMWSubIn n) (AuthGMWSubOut n)
            (fun m => RoutedNetQ n (AuthGMWSubIn n m) (AuthGMWSubBackQ n m))
            (fun m => RoutedNetR (AuthGMWSubOut n m) (AuthGMWSubBackR n m)))
          ⟨j, Sum.inr subQ⟩) subR) = _
    rw [Machine.runFrom_map, Machine.closeEval_map, Machine.runFrom_query]
    have hpar := congrArg Machine.closeEval
      (SSP.parFinDep_handle (fun m => corruptRouter C (authGMWSubFamily n cap m κ C))
        j (Sum.inr subQ) subR)
    exact (congrArg (PMF.map _) (hpar.trans (Machine.closeEval_map _ _))).trans (PMF.map_comp _ _ _)
  exact (congrArg (PMF.map _) ((congrArg (PMF.map _) hrun).trans (PMF.map_comp _ _ _))).trans
    (PMF.map_comp _ _ _)

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on a direct
`fMultiHCom n` subroutine query (session `0`). -/
theorem closeEval_authGMWReal_subNet_multiHCom (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n)) (st : AuthGMWHybridState n)
    (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.sub 0 subQ)))).run (st, sub)) =
      let res := routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ (sub 0)
      PMF.pure (.inr (.inr ⟨0, res.1⟩), (st, Function.update sub 0 res.2)) := by
  have h0 : Machine.closeEval
      (((corruptRouter C (authGMWSubFamily n cap 0 κ C)).handle (.inr subQ)).run (sub 0)) =
      PMF.pure (routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ (sub 0)) :=
    (congrArg Machine.closeEval
      ((fMultiHCom n (authGMWMultiCap n cap)).corruptRouter_handle_inr_run_pure
        κ C (fun _ _ _ => rfl) (fun _ _ => rfl) subQ (sub 0))).trans (Machine.closeEval_pure _)
  exact (closeEval_authGMWReal_subNet_gen cap κ C 0 subQ st sub).trans
    ((congrArg (PMF.map _) h0).trans (PMF.pure_map _ _))

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on a direct
pairwise `fHComMul` subroutine query (session `e.succ`). -/
theorem closeEval_authGMWReal_subNet_pairMul (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.sub e.succ subQ)))).run (st, sub)) =
      (((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)).routedStep
          C subQ |>.run (sub e.succ)).eval.map
        fun (r, hm') => (.inr (.inr ⟨e.succ, r⟩), (st, Function.update sub e.succ hm')) := by
  have he : Machine.closeEval
      (((corruptRouter C (authGMWSubFamily n cap e.succ κ C)).handle (.inr subQ)).run
        (sub e.succ)) =
      (((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)).routedStep
        C subQ |>.run (sub e.succ)).eval := by
    have hpe : authGMWSubFamily n cap e.succ =
        ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol :=
      (IdealFunctionality.toProtocol_embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (fHComMul (authGMWPairCap cap))).symm
    have hswap (P : Protocol n HComMulInput HComMulOutput HComMulBackdoor HComMulBackR)
        (hP : P = ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol) :
        ∀ (s : (P κ C).State) (hS : (P κ C).State = HComMulState),
          Machine.closeEval (((corruptRouter C (P κ C)).handle (.inr subQ)).run s) =
            ((((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
              (pair0_ne_pair1 e)).routedStep C subQ).run (cast hS s)).eval.map
                fun (r, hm') => (r, cast hS.symm hm') := by
      subst hP
      intro s _
      have hre := ((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
        (pair0_ne_pair1 e)).routedStep_eq_corruptRouter κ C subQ s
      exact ((congrArg Machine.closeEval hre).trans (Machine.closeEval_sample _)).trans
        (PMF.map_id _).symm
    exact (hswap _ hpe (sub e.succ) rfl).trans (PMF.map_id _)
  exact (closeEval_authGMWReal_subNet_gen cap κ C e.succ subQ st sub).trans
    (congrArg (PMF.map _) he)

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on the
synchronous outer-network abort tick `.abort`. -/
theorem closeEval_authGMWReal_net_abort (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.outer .abort)))).run (st, sub)) =
      PMF.pure (.inr (.inl .ack),
        ({ st with party := fun i =>
            if i ∈ C then st.party i else { st.party i with aborted := true } }, sub)) := by
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  let subR : R.State := sub
  let p' : Fin n → AuthGMWPartyState n := fun i =>
    if i ∈ C then st.party i else { st.party i with aborted := true }
  let st' : AuthGMWHybridState n := { st with party := p' }
  refine (closeEval_corruptRouter_inr_inr C (authGMWProtocol n cap κ C) (.outer .abort)
    (st, sub)).trans ?_
  refine (congrArg (PMF.map _) (Machine.closeEval_comp_handle (authGMWWrap n cap κ C) R
    (Sum.inr (.outer .abort)) st subR)).trans ?_
  have hrun : Machine.closeEval (R.runFrom (((authGMWWrap n cap κ C).handle
      (Sum.inr (.outer .abort))).run st) subR) =
      PMF.pure ((Sum.inl AuthGMWNetR.ack, st'), subR) := by
    change Machine.closeEval (R.runFrom
      (liftHetMultiParty ((fun p => (Sum.inl p.1, p.2)) <$>
        pure (AuthGMWNetR.ack, st'))) subR) = _
    rw [liftHetMultiParty_map, Machine.runFrom_map, Machine.closeEval_map,
      liftHetMultiParty_pure', Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    rfl
  exact (congrArg (PMF.map _) ((congrArg (PMF.map _) hrun).trans (PMF.pure_map _ _))).trans
    (PMF.pure_map _ _)

/-! ### General `n`-party honest share, verification, and opening correctness -/

/-- Honest `commitInput w owner b` correctness for every `n`: with arbitrary `0 × 0` masks
`r : Fin n → Bool`, the honest shares `sh i := if i = owner then b ^^ xorPeers owner r else r i`
satisfy `xorFin sh = b`, and every non-owner's pairwise `mpGMWPairLinIn` consistency check
evaluates to `false`. -/
theorem honestInputShares_correct {n : ℕ} (κ w : ℕ) (owner : Fin n) (b : Bool)
    (r : Fin n → Bool) (pBits : Fin n → ℕ → Option Bool)
    (hpShare : ∀ j ≠ owner, pBits j (mpGMWPairSlot κ w .share) = some (r j))
    (hpIn : ∀ j ≠ owner, pBits j (mpGMWPairSlot κ w .inShare) = some (r j)) :
    let sh : Fin n → Bool := fun i => if i = owner then b ^^ xorPeers owner r else r i
    xorFin sh = b ∧ ∀ j ≠ owner, xorBits (pBits j) (mpGMWPairLinIn κ w) = false := by
  intro sh
  refine ⟨?_, fun j hj => ?_⟩
  · rw [xorFin_eq_self_xor_xorPeers owner sh]
    have hpeers : xorPeers owner sh = xorPeers owner r := by
      refine foldl_xor_congr fun j hj => ?_
      have hne : j ≠ owner := (List.mem_filter.mp hj).2 |> of_decide_eq_true
      simp [sh, hne]
    rw [hpeers]
    simp only [sh, ↓reduceIte]
    cases b <;> cases xorPeers owner r <;> rfl
  · simp [xorBits, mpGMWPairLinIn, hpShare j hj, hpIn j hj]

private theorem honestLinGate_xorBits {n : ℕ} (κ w : ℕ) (g : AuthGMWGateOp)
    (sh : ℕ → Fin n → Bool) (mhBits : Fin n → ℕ → Option Bool)
    (hmhNew : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .share) =
      some (mpGMWLocalShare i (fun u => sh u i) g))
    (hmhDep : ∀ i : Fin n, ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps,
      mhBits i (mpGMWMultiSlot n κ u .share) = some (sh u i)) :
    ∀ (i : Fin n) (ids : List ℕ) (exp : Bool),
      mpGMWGateOpen κ i w (.gate g) = some (ids, exp) → xorBits (mhBits i) ids = exp := by
  intro i ids exp h
  cases g with
  | const b =>
    simp only [mpGMWGateOpen, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [xorBits, hmhNew i, mpGMWLocalShare]
  | not w₁ =>
    simp only [mpGMWGateOpen, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd := hmhDep i w₁ (by simp [AuthGMWWireOp.deps])
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hmhNew i, hd,
      Option.getD_some, mpGMWLocalShare]
    by_cases h0 : i.val = 0 <;> simp [h0]
  | xor w₁ w₂ =>
    simp only [mpGMWGateOpen, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd1 := hmhDep i w₁ (by simp [AuthGMWWireOp.deps])
    have hd2 := hmhDep i w₂ (by simp [AuthGMWWireOp.deps])
    simp only [xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor, hmhNew i, hd1, hd2,
      Option.getD_some, mpGMWLocalShare]
    cases sh w₁ i <;> cases sh w₂ i <;> rfl
  | and _ _ => simp [mpGMWGateOpen] at h

/-- Honest linear-gate (`const`, `not`, `xor`) correctness for every `n > 0`: given prior wire
shares matching `sF.wires`, the honest `mpGMWLocalShare` shares sum (`xorFin`) to the exact value
`v` returned by `sF.evalWireOp w (.gate g) = some v`, and every `fMultiHCom` gate check
`mpGMWGateOpen` evaluates under `xorBits` to its expected public constant. -/
theorem honestLinGateShares_correct {n : ℕ} (hn : 0 < n) (κ w : ℕ) (sF : AuthGMWState n)
    (g : AuthGMWGateOp) (hg : ∀ u₁ u₂, g ≠ .and u₁ u₂) (v : Bool)
    (heval : sF.evalWireOp w (.gate g) = some v) (sh : ℕ → Fin n → Bool)
    (hwire : ∀ u b, sF.wires u = some b → xorFin (sh u) = b) (mhBits : Fin n → ℕ → Option Bool)
    (hmhNew : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .share) =
      some (mpGMWLocalShare i (fun u => sh u i) g))
    (hmhDep : ∀ i : Fin n, ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps,
      mhBits i (mpGMWMultiSlot n κ u .share) = some (sh u i)) :
    xorFin (fun i => mpGMWLocalShare i (fun u => sh u i) g) = v ∧
      ∀ (i : Fin n) (ids : List ℕ) (exp : Bool),
        mpGMWGateOpen κ i w (.gate g) = some (ids, exp) → xorBits (mhBits i) ids = exp := by
  refine ⟨?_, honestLinGate_xorBits κ w g sh mhBits hmhNew hmhDep⟩
  let i0 : Fin n := ⟨0, hn⟩
  have hi0 : ∀ i : Fin n, (i.val = 0) ↔ (i = i0) := fun i =>
    ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  cases g with
  | const b =>
    simp only [AuthGMWState.evalWireOp, Option.some.injEq] at heval
    subst heval
    exact (foldl_xor_congr fun i _ => by simp only [mpGMWLocalShare, hi0 i]).trans
      (xorFin_single i0 b)
  | not w₁ =>
    cases hw₁ : sF.wires w₁ with
    | none => simp [AuthGMWState.evalWireOp, hw₁] at heval
    | some b₁ =>
      simp only [AuthGMWState.evalWireOp, hw₁, Option.map_some, Option.some.injEq] at heval
      subst heval
      have heq : (fun i : Fin n => mpGMWLocalShare i (fun u => sh u i) (.not w₁)) =
          fun i => (if i = i0 then true else false) ^^ sh w₁ i := by
        funext i
        simp only [mpGMWLocalShare, hi0 i]
        by_cases h : i = i0 <;> simp [h]
      rw [heq, xorFin_xor, xorFin_single, hwire w₁ b₁ hw₁]
      cases b₁ <;> rfl
  | xor w₁ w₂ =>
    cases hw₁ : sF.wires w₁ with
    | none => simp [AuthGMWState.evalWireOp, hw₁] at heval
    | some b₁ =>
      cases hw₂ : sF.wires w₂ with
      | none => simp [AuthGMWState.evalWireOp, hw₁, hw₂] at heval
      | some b₂ =>
        simp only [AuthGMWState.evalWireOp, hw₁, hw₂, Option.some.injEq] at heval
        subst heval
        rw [show (fun i : Fin n => mpGMWLocalShare i (fun u => sh u i) (.xor w₁ w₂)) =
            fun i => sh w₁ i ^^ sh w₂ i from rfl, xorFin_xor, hwire w₁ b₁ hw₁, hwire w₂ b₂ hw₂]
  | and w₁ w₂ => exact absurd rfl (hg w₁ w₂)

/-- Honest `and w₁ w₂` gate correctness for every `n`: given prior shares matching `sF.wires` and
arbitrary pairwise `fHComMul` cross-term shares `(uAB, uBA)` satisfying
`uAB i j ^^ uAB j i = s_{w₁, i} && s_{w₂, j}` and `uBA i j ^^ uBA j i = s_{w₂, i} && s_{w₁, j}` for
`i < j`, the honest shares `(s_{w₁, i} && s_{w₂, i}) ^^ xorPeers i (cross i)` sum (`xorFin`) to the
exact `AuthGMWState.evalWireOp` value `v`, and both `mpGMWPairLinCross` and `mpGMWLinAnd` evaluate
to `false`. -/
theorem honestAndGateShares_correct {n : ℕ} (κ w w₁ w₂ : ℕ) (sF : AuthGMWState n) (v : Bool)
    (heval : sF.evalWireOp w (.gate (.and w₁ w₂)) = some v)
    (sh : ℕ → Fin n → Bool) (hwire : ∀ u b, sF.wires u = some b → xorFin (sh u) = b)
    (uAB uBA : Fin n → Fin n → Bool)
    (hAB : ∀ i j : Fin n, i < j → (uAB i j ^^ uAB j i) = (sh w₁ i && sh w₂ j))
    (hBA : ∀ i j : Fin n, i < j → (uBA i j ^^ uBA j i) = (sh w₂ i && sh w₁ j))
    (mhBits : Fin n → ℕ → Option Bool) (pBits : Fin n → Fin n → ℕ → Option Bool)
    (hmhShare : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .share) =
      some ((sh w₁ i && sh w₂ i) ^^ xorPeers i (fun j => uAB i j ^^ uBA i j)))
    (hmhLoc : ∀ i : Fin n, mhBits i (mpGMWMultiSlot n κ w .locAnd) = some (sh w₁ i && sh w₂ i))
    (hmhCross : ∀ i j : Fin n, i ≠ j →
      mhBits i (mpGMWMultiSlot n κ w (.cross j)) = some (uAB i j ^^ uBA i j))
    (hpCross : ∀ i j : Fin n, i ≠ j →
      pBits i j (mpGMWPairSlot κ w .cross) = some (uAB i j ^^ uBA i j))
    (hpAB : ∀ i j : Fin n, i ≠ j → pBits i j (mpGMWPairSlot κ w .mulAB) = some (uAB i j))
    (hpBA : ∀ i j : Fin n, i ≠ j → pBits i j (mpGMWPairSlot κ w .mulBA) = some (uBA i j)) :
    let cross : Fin n → Fin n → Bool := fun i j => uAB i j ^^ uBA i j
    let shNew : Fin n → Bool := fun i => (sh w₁ i && sh w₂ i) ^^ xorPeers i (cross i)
    xorFin shNew = v ∧
      (∀ i j : Fin n, i ≠ j → xorBits (pBits i j) (mpGMWPairLinCross κ w) = false) ∧
      (∀ i : Fin n, xorBits (mhBits i) (mpGMWLinAnd κ w i) = false) := by
  intro cross shNew
  cases hw₁ : sF.wires w₁ with
  | none => simp [AuthGMWState.evalWireOp, hw₁] at heval
  | some b₁ =>
    cases hw₂ : sF.wires w₂ with
    | none => simp [AuthGMWState.evalWireOp, hw₁, hw₂] at heval
    | some b₂ =>
      simp only [AuthGMWState.evalWireOp, hw₁, hw₂, Option.some.injEq] at heval
      subst heval
      refine ⟨?_, fun i j hij => ?_, fun i => ?_⟩
      · rw [← hwire w₁ b₁ hw₁, ← hwire w₂ b₂ hw₂]
        refine xorFin_and_eq_diag_xor_cross (sh w₁) (sh w₂) cross fun i j hij => ?_
        have h1 := hAB i j hij
        have h2 := hBA i j hij
        dsimp only [cross]
        rw [← h1, ← h2]
        cases uAB i j <;> cases uBA i j <;> cases uAB j i <;> cases uBA j i <;> rfl
      · simp only [xorBits, mpGMWPairLinCross, List.foldl_cons, List.foldl_nil, Bool.false_xor,
          hpCross i j hij, hpAB i j hij, hpBA i j hij, Option.getD_some]
        cases uAB i j <;> cases uBA i j <;> rfl
      · simp only [xorBits, mpGMWLinAnd, List.foldl_cons, Bool.false_xor, hmhShare i, hmhLoc i,
          Option.getD_some]
        rw [foldl_xor_init, foldl_xor_map]
        have htail : ((List.finRange n).filter (· ≠ i)).foldl
            (fun acc j => acc ^^ (mhBits i (mpGMWMultiSlot n κ w (.cross j))).getD false) false =
            xorPeers i (cross i) := by
          refine foldl_xor_congr fun j hj => ?_
          have hne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
          simp [hmhCross i j hne.symm, cross]
        rw [htail]
        cases sh w₁ i && sh w₂ i <;> cases xorPeers i (cross i) <;> rfl

/-- Honest `openTo w r` reconstruction for every `n`: with arbitrary `0 × 0` pads
`pad : Fin n → Bool` and pairwise openings `mpGMWPairLinOpen`, recipient `r` reconstructs
`xorFin sh` with zero error. -/
theorem honestOpen_reconstruct_eq {n : ℕ} (κ w : ℕ) (r : Fin n) (sh pad : Fin n → Bool)
    (pBits : Fin n → ℕ → Option Bool)
    (hpShare : ∀ j ≠ r, pBits j (mpGMWPairSlot κ w .share) = some (sh j))
    (hpPad : ∀ j ≠ r, pBits j (mpGMWPairSlot κ w (.pad (pairRoleOf r j))) = some (pad j)) :
    (sh r ^^ xorPeers r fun j =>
      xorBits (pBits j) (mpGMWPairLinOpen κ w (pairRoleOf r j)) ^^ pad j) = xorFin sh := by
  rw [xorFin_eq_self_xor_xorPeers r sh]
  congr 1
  refine foldl_xor_congr fun j hj => ?_
  have hne : j ≠ r := of_decide_eq_true (List.mem_filter.mp hj).2
  simp only [xorBits, mpGMWPairLinOpen, List.foldl_cons, List.foldl_nil, Bool.false_xor,
    hpShare j hne, hpPad j hne, Option.getD_some]
  cases sh j <;> cases pad j <;> rfl

/-- Honest cross-functionality sync check: whenever `fMultiHCom n` and pairwise `fHComMul` hold
the same data bit `bit` and random mask `mask`, both `mpGMWSyncCheckIds` and `mpGMWPairCheckIds`
open to the exact broadcast response `mask ^^ (ch && bit)`. -/
theorem honestSyncCheck_eq {n : ℕ} (κ w t : ℕ) (v : Fin n) (k : AuthGMWSyncKind)
    (bit mask ch : Bool) (mhBits pBits : ℕ → Option Bool)
    (hmhD : mhBits (mpGMWMultiSlot n κ w (k.multiSlot v)) = some bit)
    (hmhM : mhBits (mpGMWMultiSlot n κ w (.mask v k t)) = some mask)
    (hpD : pBits (mpGMWPairSlot κ w k.pairSlot) = some bit)
    (hpM : pBits (mpGMWPairSlot κ w (.mask k t)) = some mask) :
    xorBits mhBits (mpGMWSyncCheckIds κ w v k t ch) = (mask ^^ (ch && bit)) ∧
      xorBits pBits (mpGMWPairCheckIds κ w k t ch) = (mask ^^ (ch && bit)) := by
  cases ch <;> simp [mpGMWSyncCheckIds, mpGMWPairCheckIds, xorBits, hmhD, hmhM, hpD, hpM]

/-! ### End-to-end `UC.exec` honest execution witness -/

private abbrev RealEnvSpec (n : ℕ) :=
  execSpec n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n)
private def envP {n : ℕ} (i : Fin n) (x : AuthGMWInput n) :
    ProbOracleComp (RealEnvSpec n) (Option AuthGMWOutput) :=
  ProbOracleComp.query (spec := RealEnvSpec n) (.inl (i, x))
private def envN {n : ℕ} (q : AuthGMWNetQ n) : ProbOracleComp (RealEnvSpec n) (AuthGMWRealR n) :=
  ProbOracleComp.query (spec := RealEnvSpec n) (.inr (.inr (.outer q)))

/-- Honest `n`-party `UC.exec` probe environment on `authGMWProtocol n cap` (`C = ∅`): submits
`commitInput 0 i₀ b`, `gate 1 (.const b)`, and `openTo 0 i₀` at party `i₀`, checks pre-abort
`queryWire 0 = none` and `queryOpen 0 = none` (zero abort), triggers `AuthGMWNetQ.abort`, and
checks post-abort `queryWire 0 = some .aborted` at `i₀`. -/
def authGMWHonestProbeEnv {n : ℕ} (i₀ : Fin n) (b : Bool) :
    Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n) := fun _ _ => do
  let _ ← envP i₀ (.commitInput 0 i₀ b)
  let _ ← envP i₀ (.gate 1 (.const b))
  let _ ← envP i₀ (.openTo 0 i₀)
  let rw0 ← envP i₀ (.queryWire 0)
  let ro0 ← envP i₀ (.queryOpen 0)
  let _ ← envN .abort
  let rw1 ← envP i₀ (.queryWire 0)
  pure (rw0.isNone && ro0.isNone && decide (rw1 = some .aborted))

private def mkRealSt {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ C) :
    (corruptRouter C (authGMWProtocol n cap κ C)).State :=
  (st, sub)

private theorem closeEval_honestParty_noChange {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (i : Fin n)
    (x : AuthGMWInput n) (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ ∅)
    (r : Option AuthGMWOutput) (h : (st.party i).onInput (cap κ) i x = (r, st.party i)) :
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol n cap κ ∅)).handle (.inl (i, x))).run
      (mkRealSt st sub)) = PMF.pure (r, mkRealSt st sub) := by
  have h0 := closeEval_authGMWReal_party n cap κ ∅ i x st sub
  rw [ite_eq_right (Finset.notMem_empty i), h] at h0
  dsimp only at h0
  have hupd : st.updParty i (st.party i) = st := by
    simp [AuthGMWHybridState.updParty, Function.update_eq_self]
  rw [hupd] at h0
  exact h0

private theorem closeEval_honestParty_upd {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (i : Fin n)
    (x : AuthGMWInput n) (st : AuthGMWHybridState n) (sub : AuthGMWSubState n cap κ ∅) :
    Machine.closeEval (((corruptRouter ∅ (authGMWProtocol n cap κ ∅)).handle (.inl (i, x))).run
      (mkRealSt st sub)) =
      PMF.pure (((st.party i).onInput (cap κ) i x).1,
        mkRealSt (st.updParty i ((st.party i).onInput (cap κ) i x).2) sub) := by
  have h0 := closeEval_authGMWReal_party n cap κ ∅ i x st sub
  rw [ite_eq_right (Finset.notMem_empty i)] at h0
  exact h0

private theorem honestInit_eval {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) :
    let sub0 : AuthGMWSubState n cap κ ∅ :=
      Fin.cases (MultiHComState.init n (authGMWMultiCap n cap κ))
        (fun _ => HComMulState.init (authGMWPairCap cap κ) ∅)
    (corruptRouter ∅ (authGMWProtocol n cap κ ∅)).init.eval = PMF.pure (mkRealSt {} sub0) := by
  intro sub0
  have hsubInit : (hetSessionRouter ∅ fun j => authGMWSubFamily n cap j κ ∅).init =
      pure (sub0 : (hetSessionRouter ∅ fun j => authGMWSubFamily n cap j κ ∅).State) := by
    have hf : ∀ j : Fin (pairCount n + 1),
        (corruptRouter ∅ (authGMWSubFamily n cap j κ ∅)).init = pure (sub0 j) := fun j => by
      refine Fin.cases rfl (fun e => ?_) j
      have hc : pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) ∅ = ∅ := by
        ext x
        simp [pairCorrupt]
      change pure (HComMulState.init (authGMWPairCap cap κ)
        (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) ∅)) =
        pure (HComMulState.init (authGMWPairCap cap κ) ∅)
      rw [hc]
    change OracleComp.pi (fun j => (corruptRouter ∅ (authGMWSubFamily n cap j κ ∅)).init) =
      pure sub0
    exact (congrArg OracleComp.pi (funext hf)).trans (OracleComp.pi_pure sub0)
  have hcomp : (corruptRouter ∅ (authGMWProtocol n cap κ ∅)).init = pure (mkRealSt {} sub0) := by
    let sub0R : (hetSessionRouter ∅ fun j => authGMWSubFamily n cap j κ ∅).State := sub0
    have hsubR : (hetSessionRouter ∅ fun j => authGMWSubFamily n cap j κ ∅).init =
        pure sub0R := hsubInit
    change ((hetSessionRouter ∅ fun j => authGMWSubFamily n cap j κ ∅).init >>= fun s2 =>
      pure (({} : AuthGMWHybridState n) : (authGMWWrap n cap κ ∅).State) >>= fun s1 =>
        pure (s1, s2)) = pure (mkRealSt {} sub0)
    refine (congrArg (· >>= _) hsubR).trans ?_
    rw [pure_bind, pure_bind]
    rfl
  exact (congrArg ProbComp.eval hcomp).trans (ProbComp.eval_pure _)

private theorem onInput_pres_flags {n : ℕ} (c : ℕ) (i : Fin n) (x : AuthGMWInput n)
    (p : AuthGMWPartyState n) :
    ((p.onInput c i x).2).aborted = p.aborted ∧
      ((p.onInput c i x).2).ready = p.ready ∧ ((p.onInput c i x).2).opened = p.opened := by
  cases x <;> dsimp only [AuthGMWPartyState.onInput] <;> split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- End-to-end `UC.exec` honest execution witness across all `n : ℕ`, `i₀ : Fin n`, `cap : ℕ → ℕ`,
`κ : ℕ`, `b : Bool`, and `z : List Bool`: `authGMWHonestProbeEnv i₀ b` outputs `true` with
probability `1` against `authGMWProtocol n cap` and `dummyAdversary` at `C = ∅`. -/
theorem eval_exec_authGMW_honestProbeEnv {n : ℕ} (cap : ℕ → ℕ) (i₀ : Fin n) (b : Bool) (κ : ℕ)
    (z : List Bool) :
    (exec (authGMWProtocol n cap) (dummyAdversary n _ _) ∅ (authGMWHonestProbeEnv i₀ b) κ z).eval =
      PMF.pure true := by
  let R := corruptRouter ∅ (authGMWProtocol n cap κ ∅)
  let sub0 : AuthGMWSubState n cap κ ∅ :=
    Fin.cases (MultiHComState.init n (authGMWMultiCap n cap κ))
      (fun _ => HComMulState.init (authGMWPairCap cap κ) ∅)
  let st0 : AuthGMWHybridState n := {}
  let st1 := st0.updParty i₀ ((st0.party i₀).onInput (cap κ) i₀ (.commitInput 0 i₀ b)).2
  let st2 := st1.updParty i₀ ((st1.party i₀).onInput (cap κ) i₀ (.gate 1 (.const b))).2
  let st3 := st2.updParty i₀ ((st2.party i₀).onInput (cap κ) i₀ (.openTo 0 i₀)).2
  have h1 := onInput_pres_flags (cap κ) i₀ (.commitInput 0 i₀ b) (st0.party i₀)
  have h2 := onInput_pres_flags (cap κ) i₀ (.gate 1 (.const b)) (st1.party i₀)
  have h3 := onInput_pres_flags (cap κ) i₀ (.openTo 0 i₀) (st2.party i₀)
  have hflags : (st3.party i₀).aborted = false ∧ (st3.party i₀).ready 0 = false ∧
      (st3.party i₀).opened 0 = none := by
    simp only [st3, st2, st1, AuthGMWHybridState.updParty, Function.update_self] at h2 h3 ⊢
    exact ⟨h3.1.trans (h2.1.trans h1.1),
      (congrFun (h3.2.1.trans (h2.2.1.trans h1.2.1)) 0),
      (congrFun (h3.2.2.trans (h2.2.2.trans h1.2.2)) 0)⟩
  let pAb : Fin n → AuthGMWPartyState n := fun i =>
    if i ∈ (∅ : Finset (Fin n)) then st3.party i else { st3.party i with aborted := true }
  let stAb : AuthGMWHybridState n := { st3 with party := pAb }
  have hab : Machine.closeEval ((R.handle (.inr (.inr (.outer .abort)))).run (mkRealSt st3 sub0)) =
      PMF.pure (.inr (.inl .ack), mkRealSt stAb sub0) :=
    closeEval_authGMWReal_net_abort n cap κ ∅ st3 sub0
  have hp4 := closeEval_honestParty_noChange cap κ i₀ (.queryWire 0) st3 sub0 none
    (by simp [AuthGMWPartyState.onInput, hflags.1, hflags.2.1])
  have hp5 := closeEval_honestParty_noChange cap κ i₀ (.queryOpen 0) st3 sub0 none
    (by simp [AuthGMWPartyState.onInput, hflags.1, hflags.2.2])
  have hp6 := closeEval_honestParty_noChange cap κ i₀ (.queryWire 0) stAb sub0 (some .aborted)
    (by simp [AuthGMWPartyState.onInput, stAb, pAb, Finset.notMem_empty, hflags.2.1])
  rw [exec_dummyAdversary, Machine.eval_run_eq_bind_closeEval]
  change (R.init.eval.bind fun s =>
    (Machine.closeEval (R.runFrom (authGMWHonestProbeEnv i₀ b κ z) s)).map Prod.fst) = PMF.pure true
  rw [honestInit_eval cap κ, PMF.pure_bind]
  dsimp only [authGMWHonestProbeEnv, envP, envN]
  rw [Machine.closeEval_runFrom_query_pure R _ (mkRealSt st0 sub0) _ (mkRealSt st1 sub0) _
      (closeEval_honestParty_upd cap κ i₀ (.commitInput 0 i₀ b) st0 sub0),
    Machine.closeEval_runFrom_query_pure R _ (mkRealSt st1 sub0) _ (mkRealSt st2 sub0) _
      (closeEval_honestParty_upd cap κ i₀ (.gate 1 (.const b)) st1 sub0),
    Machine.closeEval_runFrom_query_pure R _ (mkRealSt st2 sub0) _ (mkRealSt st3 sub0) _
      (closeEval_honestParty_upd cap κ i₀ (.openTo 0 i₀) st2 sub0),
    Machine.closeEval_runFrom_query_pure R _ (mkRealSt st3 sub0) _ (mkRealSt st3 sub0) _ hp4,
    Machine.closeEval_runFrom_query_pure R _ (mkRealSt st3 sub0) _ (mkRealSt st3 sub0) _ hp5,
    Machine.closeEval_runFrom_query_pure R _ (mkRealSt st3 sub0) _ (mkRealSt stAb sub0) _ hab,
    Machine.closeEval_runFrom_query_pure R _ (mkRealSt stAb sub0) _ (mkRealSt stAb sub0) _ hp6]
  change (Machine.closeEval (R.runFrom (pure true) (mkRealSt stAb sub0))).map Prod.fst =
    PMF.pure true
  rw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

end Cslib.Crypto.Protocols.UC

end
