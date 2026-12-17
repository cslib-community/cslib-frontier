/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Multi-Party Globally Consistent XOR-Homomorphic Bit Commitment (`fMultiHCom`) and Pair Layout

This module defines the `n`-party globally consistent (1-to-all) XOR-homomorphic bit-commitment
ideal functionality `fMultiHCom n cap` for this library's call-bounded, static-corruption,
pull-based UC execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, adapting
[Canetti2020], Section 4, and [CanettiFischlin2001], Figure 2; oracle call counts only, with
unbounded local computation). It also provides the ordered-pair session indexing (`pairList`,
`pairCount`, `findPair`, `pairRoleOf`), check keys (`CheckKey`, `VerKey`), and disjoint slot layout
(`multiHComPairCap`, `multiHComDataSlot`, `multiHComMaskSlot`, `multiHComCheckIds`) used to realize
from pairwise two-party `fHCom2` instances (`MultiHComProtocol.lean`), providing the ideal
functionality and session/slot indexing for multi-party `fAuthGMW` (`#1212`; simulator, invariant,
single-step simulation, and full UC security proofs follow in separate PRs).

## Boundary cases (`n = 0`, `n = 1`, `n = 2`)

* `n = 0`: `Fin 0` is empty, `pairCount 0 = 0`, and no party or backdoor query can be formed.
* `n = 1`: `pairCount 1 = 0`; the unique party `0 : Fin 1` has no distinct peer `j ≠ 0`, so
  `queryCommit` and `queryOpen` always return `none`.
* `n = 2`: `pairCount 2 = 1` with unique pair `(0, 1)`, matching `fHCom2 cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComInput`, `MultiHComOutput`, `MultiHComBackdoor`,
  `MultiHComBank`, `MultiHComState`, `fMultiHCom`: interface, state, and ideal functionality for
  `n`-party globally consistent XOR-homomorphic bit commitment.
* `Cslib.Crypto.Protocols.UC.pairList`, `pairCount`, `pairAt`, `pair0`, `pair1`, `findPair`,
  `pairRoleOf`: canonical indexing of unordered pairs `{p₀, p₁}` (`p₀ < p₁`) in `Fin n`.
* `Cslib.Crypto.Protocols.UC.CheckKey`, `VerKey`, `multiHComPairCap`, `multiHComDataSlot`,
  `multiHComMaskSlot`, `multiHComCheckIds`: consistency-check keys, capacity schedule, and disjoint
  pairwise slot layout (`κ + 1` check rounds per challenger so `κ = 0` has non-empty verification).

## Main results

* `Cslib.Crypto.Protocols.UC.fMultiHCom_polyBounded`: zero-call budget bound for `fMultiHCom`.
* `Cslib.Crypto.Protocols.UC.pair0_lt_pair1`, `pairEmb_findPair_self`, `pairEmb_findPair_other`,
  `findPair_comm`, `findPair_of_pairEmb`: pair-indexing soundness and symmetry laws.
* `Cslib.Crypto.Protocols.UC.multiHComPairCap_polynomiallyBounded`,
  `multiHComDataSlot_ne_maskSlot`, `multiHComCheckIds_ne_map_dataSlot`,
  `multiHComCheckIds_inj`: polynomial capacity closure and slot/opening disjointness.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and ideal
  functionalities.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface generalized here to multi-verifier XOR-homomorphic banks.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Ideal `n`-party globally consistent XOR-homomorphic commitment (`fMultiHCom`) -/

/-- Party inputs to `fMultiHCom n cap`: commit a bit in one's own bank, open a linear XOR
combination in one's own bank, or poll another sender's bank for a receipt or opening. -/
inductive MultiHComInput (n : ℕ) : Type
  | commit (id : ℕ) (b : Bool)
  | openLin (ids : List ℕ)
  | queryCommit (sender : Fin n) (id : ℕ)
  | queryOpen (sender : Fin n) (ids : List ℕ)
  deriving DecidableEq, Repr

/-- Party and backdoor outputs of `fMultiHCom n cap`. -/
inductive MultiHComOutput (n : ℕ) : Type
  | committed (sender : Fin n) (id : ℕ)
  | openedLin (sender : Fin n) (ids : List ℕ) (val : Bool)
  | aborted
  deriving DecidableEq, Repr

/-- Backdoor queries of `fMultiHCom n cap`: inspect status, deliver receipts or openings to a
receiver `r ≠ sender`, or abort `sender`'s bank. -/
inductive MultiHComBackdoor (n : ℕ) : Type
  | queryCommit (sender : Fin n) (id : ℕ)
  | queryOpen (sender : Fin n) (ids : List ℕ)
  | deliverCommit (sender : Fin n) (id : ℕ) (receiver : Fin n)
  | deliverOpen (sender : Fin n) (ids : List ℕ) (receiver : Fin n)
  | abort (sender : Fin n)
  deriving DecidableEq, Repr

/-- Single globally consistent commitment bank owned by one sender in `fMultiHCom n cap`. -/
@[ext]
structure MultiHComBank (n : ℕ) : Type where
  /-- Dynamic slot capacity `cap κ` captured at initialization. -/
  cap : ℕ
  /-- Write-once globally consistent committed bits at slots `id < cap`. -/
  bits : ℕ → Option Bool := fun _ => none
  /-- Per-receiver commitment delivery flags keyed by `(id, receiver)`. -/
  comDelivered : ℕ × Fin n → Bool := fun _ => false
  /-- Linear combinations opened by the sender, storing their XOR value. -/
  opened : List ℕ → Option Bool := fun _ => none
  /-- Per-receiver linear-opening delivery flags keyed by `(ids, receiver)`. -/
  openDelivered : List ℕ × Fin n → Bool := fun _ => false
  /-- Sticky abort flag for this sender's bank (already-delivered outputs persist). -/
  aborted : Bool := false

/-- Whether every slot in `ids` has been committed in bank `bk`. -/
def MultiHComBank.allCommitted {n : ℕ} (bk : MultiHComBank n) (ids : List ℕ) : Bool :=
  ids.all fun id => (bk.bits id).isSome

/-- Internal state of `fMultiHCom n cap`: one globally consistent bank per sender `Fin n`. -/
@[ext]
structure MultiHComState (n : ℕ) : Type where
  /-- Globally consistent commitment bank owned by each sender. -/
  bank : Fin n → MultiHComBank n

/-- Initial `MultiHComState` with slot capacity `c` in every sender's bank. -/
def MultiHComState.init (n c : ℕ) : MultiHComState n :=
  { bank := fun _ => { cap := c } }

/-- Pure party-port step of `fMultiHCom n cap`. -/
def MultiHComState.stepInput {n : ℕ} (i : Fin n) (x : MultiHComInput n) (s : MultiHComState n) :
    Option (MultiHComOutput n) × MultiHComState n :=
  match x with
  | .commit id b =>
    let bk := s.bank i
    if id < bk.cap && (bk.bits id).isNone then
      let bk' : MultiHComBank n := { bk with bits := Function.update bk.bits id (some b) }
      (none, { bank := Function.update s.bank i bk' })
    else (none, s)
  | .openLin ids =>
    let bk := s.bank i
    if bk.allCommitted ids then
      let bk' : MultiHComBank n :=
        { bk with opened := Function.update bk.opened ids (some (xorBits bk.bits ids)) }
      (none, { bank := Function.update s.bank i bk' })
    else (none, s)
  | .queryCommit sender id =>
    if i ≠ sender then
      let bk := s.bank sender
      (if bk.comDelivered (id, i) then some (.committed sender id)
        else if bk.aborted then some .aborted else none, s)
    else (none, s)
  | .queryOpen sender ids =>
    if i ≠ sender then
      let bk := s.bank sender
      (if bk.openDelivered (ids, i) then (bk.opened ids).map (.openedLin sender ids)
        else if bk.aborted then some .aborted else none, s)
    else (none, s)

/-- Pure backdoor step of `fMultiHCom n cap`. -/
def MultiHComState.stepBackdoor {n : ℕ} (q : MultiHComBackdoor n) (s : MultiHComState n) :
    Option (MultiHComOutput n) × MultiHComState n :=
  match q with
  | .queryCommit sender id =>
    let bk := s.bank sender
    (if (bk.bits id).isSome then some (.committed sender id)
      else if bk.aborted then some .aborted else none, s)
  | .queryOpen sender ids =>
    let bk := s.bank sender
    (match bk.opened ids with
      | some v => some (.openedLin sender ids v)
      | none => if bk.aborted then some .aborted else none, s)
  | .deliverCommit sender id r =>
    let bk := s.bank sender
    if r ≠ sender && !bk.aborted && (bk.bits id).isSome then
      let bk' : MultiHComBank n :=
        { bk with comDelivered := Function.update bk.comDelivered (id, r) true }
      (none, { bank := Function.update s.bank sender bk' })
    else (none, s)
  | .deliverOpen sender ids r =>
    let bk := s.bank sender
    if r ≠ sender && !bk.aborted && (bk.opened ids).isSome then
      let bk' : MultiHComBank n :=
        { bk with openDelivered := Function.update bk.openDelivered (ids, r) true }
      (none, { bank := Function.update s.bank sender bk' })
    else (none, s)
  | .abort sender =>
    let bk := s.bank sender
    (none, { bank := Function.update s.bank sender { bk with aborted := true } })

/-- Ideal `n`-party globally consistent XOR-homomorphic bit-commitment functionality
`fMultiHCom n cap`. -/
def fMultiHCom (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)) where
  State := MultiHComState n
  init κ _ := pure (MultiHComState.init n (cap κ))
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- `fMultiHCom n cap` is deterministic and has constant polynomial call budget `0`. -/
theorem fMultiHCom_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (fMultiHCom n cap).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;>
    exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)

/-! ### Ordered-pair indexing over `Fin n` -/

/-- Canonical duplicate-free list of all strictly ordered pairs `(i, j)` with `i < j` in `Fin n`. -/
def pairList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Number of unordered pairs of distinct parties among `n` parties. -/
def pairCount (n : ℕ) : ℕ := (pairList n).length

/-- The strictly ordered pair `(p₀, p₁)` at session index `e : Fin (pairCount n)`. -/
def pairAt {n : ℕ} (e : Fin (pairCount n)) : Fin n × Fin n :=
  (pairList n)[e.val]'e.isLt

/-- First (smaller) endpoint of pairwise session `e`. -/
def pair0 {n : ℕ} (e : Fin (pairCount n)) : Fin n := (pairAt e).1

/-- Second (larger) endpoint of pairwise session `e`. -/
def pair1 {n : ℕ} (e : Fin (pairCount n)) : Fin n := (pairAt e).2

/-- Membership in `pairList n` is equivalent to `p.1 < p.2`. -/
theorem mem_pairList_iff {n : ℕ} (p : Fin n × Fin n) : p ∈ pairList n ↔ p.1 < p.2 := by
  simp only [pairList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, h⟩
    cases h
    exact hij
  · intro h
    exact ⟨p.1, p.2, h, Prod.mk.eta⟩

/-- `pairList n` has no duplicate pairs. -/
theorem pairList_nodup (n : ℕ) : (pairList n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_finRange n).filter _).map fun _ _ h => (Prod.mk.inj h).2
  · refine (List.nodup_finRange n).imp_of_mem fun {i j} _ _ hij => ?_
    intro x hxi hxj
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hxi hxj
    rcases hxi with ⟨_, _, rfl⟩
    rcases hxj with ⟨_, _, h⟩
    exact hij (Prod.mk.inj h).1.symm

/-- Every pairwise session `e` has `pair0 e < pair1 e`. -/
theorem pair0_lt_pair1 {n : ℕ} (e : Fin (pairCount n)) : pair0 e < pair1 e :=
  (mem_pairList_iff (pairAt e)).mp (List.getElem_mem e.isLt)

/-- Every pairwise session `e` connects two distinct parties (`pair0 e ≠ pair1 e`). -/
theorem pair0_ne_pair1 {n : ℕ} (e : Fin (pairCount n)) : pair0 e ≠ pair1 e :=
  ne_of_lt (pair0_lt_pair1 e)

/-- Distinct session indices name distinct ordered pairs. -/
theorem pairAt_injective {n : ℕ} : Function.Injective (@pairAt n) := fun _ _ h =>
  (List.nodup_iff_injective_getElem.mp (pairList_nodup n)) h

/-- Canonical ordered pair `(min i j, max i j)` for two distinct parties `i ≠ j`. -/
def orderedPair {n : ℕ} (i j : Fin n) : Fin n × Fin n :=
  if i < j then (i, j) else (j, i)

theorem orderedPair_mem_pairList {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    orderedPair i j ∈ pairList n := by
  rw [mem_pairList_iff]
  dsimp only [orderedPair]
  split_ifs with h
  · exact h
  · exact lt_of_le_of_ne (le_of_not_gt h) hne.symm

/-- Unique pairwise session index connecting two distinct parties `i ≠ j`. -/
def findPair {n : ℕ} (i j : Fin n) (hne : i ≠ j) : Fin (pairCount n) :=
  ⟨(pairList n).idxOf (orderedPair i j),
    List.idxOf_lt_length_of_mem (orderedPair_mem_pairList hne)⟩

/-- Two-party role (`0` or `1`) played by `i` in the pairwise session between `i` and `j`. -/
def pairRoleOf {n : ℕ} (i j : Fin n) : Fin 2 :=
  if i < j then 0 else 1

theorem pairAt_findPair {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    pairAt (findPair i j hne) = orderedPair i j :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (orderedPair_mem_pairList hne))

/-- Swapping the two distinct parties selects the same pairwise session. -/
theorem findPair_comm {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    findPair j i hne.symm = findPair i j hne := by
  apply pairAt_injective
  rw [pairAt_findPair, pairAt_findPair]
  dsimp only [orderedPair]
  by_cases h : i < j
  · simp [h, not_lt.mpr (le_of_lt h)]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    simp [h, hji]

/-- Swapping `i` and `j` flips `pairRoleOf`. -/
theorem pairRoleOf_comm {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    pairRoleOf j i = 1 - pairRoleOf i j := by
  dsimp only [pairRoleOf]
  by_cases h : i < j
  · simp [h, not_lt.mpr (le_of_lt h)]
  · have hji : j < i := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    simp [h, hji]

/-- `pairEmb` on `findPair i j hne` maps `pairRoleOf i j` to `i`. -/
theorem pairEmb_findPair_self {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    let e := findPair i j hne
    pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pairRoleOf i j) = i := by
  intro e
  have hat : pairAt e = orderedPair i j := pairAt_findPair hne
  have h0 : pair0 e = (orderedPair i j).1 := congrArg Prod.fst hat
  have h1 : pair1 e = (orderedPair i j).2 := congrArg Prod.snd hat
  dsimp only [pairRoleOf]
  split_ifs with h
  · exact h0.trans (congrArg Prod.fst (ite_eq_left h))
  · exact h1.trans (congrArg Prod.snd (ite_eq_right h))

/-- `pairEmb` on `findPair i j hne` maps `1 - pairRoleOf i j` to `j`. -/
theorem pairEmb_findPair_other {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    let e := findPair i j hne
    pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - pairRoleOf i j) = j := by
  intro e
  have hat : pairAt e = orderedPair i j := pairAt_findPair hne
  have h0 : pair0 e = (orderedPair i j).1 := congrArg Prod.fst hat
  have h1 : pair1 e = (orderedPair i j).2 := congrArg Prod.snd hat
  dsimp only [pairRoleOf]
  split_ifs with h
  · exact h1.trans (congrArg Prod.snd (ite_eq_left h))
  · exact h0.trans (congrArg Prod.fst (ite_eq_right h))

/-- Recovering `e` from its endpoints `(pair0 e, pair1 e)`. -/
theorem findPair_pair0_pair1 {n : ℕ} (e : Fin (pairCount n)) :
    findPair (pair0 e) (pair1 e) (pair0_ne_pair1 e) = e := by
  apply pairAt_injective
  rw [pairAt_findPair, orderedPair, ite_eq_left (pair0_lt_pair1 e)]
  rfl

/-- Recovering `(e, role)` from the embedded pair endpoints of `e`. -/
theorem findPair_of_pairEmb {n : ℕ} (e : Fin (pairCount n)) (role : Fin 2) :
    let i := pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
    let j := pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - role)
    ∃ hne : i ≠ j, findPair i j hne = e ∧ pairRoleOf i j = role := by
  fin_cases role
  · refine ⟨pair0_ne_pair1 e, findPair_pair0_pair1 e, ?_⟩
    simp [pairRoleOf, pair0_lt_pair1 e]
  · refine ⟨(pair0_ne_pair1 e).symm, ?_, ?_⟩
    · change findPair (pair1 e) (pair0 e) (pair0_ne_pair1 e).symm = e
      exact (findPair_comm (pair0_ne_pair1 e)).trans (findPair_pair0_pair1 e)
    · simp [pairRoleOf, not_lt.mpr (le_of_lt (pair0_lt_pair1 e))]

/-! ### Check keys, pairwise `fHCom2` capacity, and disjoint slot layout -/

/-- Identifier for one cross-verifier consistency-check round on `(sender, id)` challenged by
`challenger` at repetition index `round < κ + 1`. -/
structure CheckKey (n : ℕ) : Type where
  /-- Committer whose slot is being checked. -/
  sender : Fin n
  /-- Logical slot index `< cap κ`. -/
  id : ℕ
  /-- Party supplying the challenge bit (`challenger ≠ sender`). -/
  challenger : Fin n
  /-- Repetition index `< κ + 1`. -/
  round : ℕ
  deriving DecidableEq, Repr

/-- Identifier for verifier `verifier`'s check of one consistency round `check`. -/
structure VerKey (n : ℕ) : Type where
  /-- Verifier (`verifier ≠ check.sender`). -/
  verifier : Fin n
  /-- Underlying consistency-check round. -/
  check : CheckKey n
  deriving DecidableEq, Repr

/-- Per-pair `fHCom2` slot capacity for `n` parties, logical slot capacity `cap κ`, and `κ + 1`
consistency-check mask slots per challenger. -/
def multiHComPairCap (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (n * (κ + 1) + 1) * cap κ

/-- `multiHComPairCap` preserves polynomial boundedness. -/
theorem multiHComPairCap_polynomiallyBounded (n : ℕ) {cap : ℕ → ℕ}
    (hcap : PolynomiallyBounded cap) : PolynomiallyBounded (multiHComPairCap n cap) := by
  unfold multiHComPairCap
  fun_prop

/-- Pairwise `fHCom2` slot storing logical slot `id`'s committed bit. -/
def multiHComDataSlot (n κ id : ℕ) : ℕ :=
  id * (n * (κ + 1) + 1)

/-- Pairwise `fHCom2` slot storing the consistency-check mask bit for `(id, k, t)`. -/
def multiHComMaskSlot {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) : ℕ :=
  id * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1) + t

/-- Pairwise `openLin` index list opened in response to challenge `c` on `(id, k, t)`. -/
def multiHComCheckIds {n : ℕ} (κ id : ℕ) (k : Fin n) (t : ℕ) (c : Bool) : List ℕ :=
  if c then [multiHComMaskSlot κ id k t, multiHComDataSlot n κ id]
  else [multiHComMaskSlot κ id k t]

private theorem maskOffset_lt {n κ t : ℕ} (k : Fin n) (ht : t < κ + 1) :
    k.val * (κ + 1) + t < n * (κ + 1) := by
  have hk : k.val + 1 ≤ n := k.isLt
  calc
    k.val * (κ + 1) + t < k.val * (κ + 1) + (κ + 1) := Nat.add_lt_add_left ht _
    _ = (k.val + 1) * (κ + 1) := by ring
    _ ≤ n * (κ + 1) := Nat.mul_le_mul_right (κ + 1) hk

theorem multiHComDataSlot_lt {n κ c id : ℕ} (hid : id < c) :
    multiHComDataSlot n κ id < (n * (κ + 1) + 1) * c := by
  unfold multiHComDataSlot
  have h1 : id + 1 ≤ c := hid
  calc
    id * (n * (κ + 1) + 1) < (id + 1) * (n * (κ + 1) + 1) := by nlinarith
    _ ≤ c * (n * (κ + 1) + 1) := Nat.mul_le_mul_right _ h1
    _ = (n * (κ + 1) + 1) * c := Nat.mul_comm _ _

theorem multiHComMaskSlot_lt {n κ c id t : ℕ} (hid : id < c) (k : Fin n) (ht : t < κ + 1) :
    multiHComMaskSlot κ id k t < (n * (κ + 1) + 1) * c := by
  unfold multiHComMaskSlot
  have hkt := maskOffset_lt k ht
  have h1 : id + 1 ≤ c := hid
  calc
    id * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1) + t
        < id * (n * (κ + 1) + 1) + (n * (κ + 1) + 1) := by omega
    _ = (id + 1) * (n * (κ + 1) + 1) := by ring
    _ ≤ c * (n * (κ + 1) + 1) := Nat.mul_le_mul_right _ h1
    _ = (n * (κ + 1) + 1) * c := Nat.mul_comm _ _

theorem multiHComDataSlot_inj {n κ id₁ id₂ : ℕ}
    (h : multiHComDataSlot n κ id₁ = multiHComDataSlot n κ id₂) : id₁ = id₂ :=
  Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h

theorem multiHComDataSlot_ne_maskSlot {n κ id₁ id₂ t : ℕ} (k : Fin n) (ht : t < κ + 1) :
    multiHComDataSlot n κ id₁ ≠ multiHComMaskSlot κ id₂ k t := by
  unfold multiHComDataSlot multiHComMaskSlot
  have hkt := maskOffset_lt k ht
  intro h
  have hm := congrArg (· % (n * (κ + 1) + 1)) h
  have hl : (id₁ * (n * (κ + 1) + 1)) % (n * (κ + 1) + 1) = 0 := Nat.mul_mod_left _ _
  have hr : (id₂ * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1) + t) % (n * (κ + 1) + 1) =
      1 + k.val * (κ + 1) + t := by
    rw [show id₂ * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1) + t =
        (1 + k.val * (κ + 1) + t) + id₂ * (n * (κ + 1) + 1) by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem multiHComMaskSlot_inj {n κ id₁ id₂ t₁ t₂ : ℕ} {k₁ k₂ : Fin n}
    (ht₁ : t₁ < κ + 1) (ht₂ : t₂ < κ + 1)
    (h : multiHComMaskSlot κ id₁ k₁ t₁ = multiHComMaskSlot κ id₂ k₂ t₂) :
    id₁ = id₂ ∧ k₁ = k₂ ∧ t₁ = t₂ := by
  unfold multiHComMaskSlot at h
  have hkt₁ := maskOffset_lt k₁ ht₁
  have hkt₂ := maskOffset_lt k₂ ht₂
  have hdiv : ∀ (id : ℕ) (k : Fin n) (t : ℕ), k.val * (κ + 1) + t < n * (κ + 1) →
      (id * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1) + t) / (n * (κ + 1) + 1) = id := by
    intro id k t hkt
    rw [show id * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1) + t =
        (1 + k.val * (κ + 1) + t) + (n * (κ + 1) + 1) * id by ring,
      Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), zero_add]
  have hid : id₁ = id₂ := by
    have hq := congrArg (· / (n * (κ + 1) + 1)) h
    rwa [hdiv id₁ k₁ t₁ hkt₁, hdiv id₂ k₂ t₂ hkt₂] at hq
  subst hid
  have hrem : k₁.val * (κ + 1) + t₁ = k₂.val * (κ + 1) + t₂ := by omega
  have hkdiv := congrArg (· / (κ + 1)) hrem
  rw [Nat.mul_comm k₁.val (κ + 1), Nat.mul_comm k₂.val (κ + 1),
    Nat.mul_add_div (Nat.succ_pos κ), Nat.mul_add_div (Nat.succ_pos κ),
    Nat.div_eq_of_lt ht₁, Nat.div_eq_of_lt ht₂] at hkdiv
  have hk : k₁ = k₂ := Fin.ext (by omega)
  subst hk
  exact ⟨rfl, rfl, by omega⟩

/-- Every consistency-check linear-opening list is disjoint from every user `ids.map dataSlot`. -/
theorem multiHComCheckIds_ne_map_dataSlot {n κ id t : ℕ} (k : Fin n) (ht : t < κ + 1)
    (c : Bool) (ids : List ℕ) :
    multiHComCheckIds κ id k t c ≠ ids.map (multiHComDataSlot n κ) := by
  intro h
  cases ids with
  | nil => cases c <;> simp [multiHComCheckIds] at h
  | cons _ _ =>
    cases c <;> simp only [multiHComCheckIds, ↓reduceIte, Bool.false_eq_true, List.map_cons,
      List.cons.injEq] at h
    · exact multiHComDataSlot_ne_maskSlot k ht h.1.symm
    · exact multiHComDataSlot_ne_maskSlot k ht h.1.symm

/-- Equal `multiHComCheckIds` lists force equal `(id, k, t, c)` parameters. -/
theorem multiHComCheckIds_inj {n κ id₁ id₂ t₁ t₂ : ℕ} {k₁ k₂ : Fin n} {c₁ c₂ : Bool}
    (ht₁ : t₁ < κ + 1) (ht₂ : t₂ < κ + 1)
    (h : multiHComCheckIds κ id₁ k₁ t₁ c₁ = multiHComCheckIds κ id₂ k₂ t₂ c₂) :
    id₁ = id₂ ∧ k₁ = k₂ ∧ t₁ = t₂ ∧ c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp only [multiHComCheckIds, ↓reduceIte, Bool.false_eq_true,
    List.cons.injEq, and_true, and_false, reduceCtorEq] at h
  · obtain ⟨hid, hk, ht⟩ := multiHComMaskSlot_inj ht₁ ht₂ h
    exact ⟨hid, hk, ht, rfl⟩
  · obtain ⟨hid, hk, ht⟩ := multiHComMaskSlot_inj ht₁ ht₂ h.1
    exact ⟨hid, hk, ht, rfl⟩

end Cslib.Crypto.Protocols.UC

end
