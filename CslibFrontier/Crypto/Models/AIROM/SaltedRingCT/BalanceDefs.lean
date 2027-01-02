/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRingCT.Defs
public import CslibFrontier.Languages.Probabilistic.Forking
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing

/-!
# Salted RingCT Balance/Spend Unforgeability Games and Memoized Forking Setup

Defines:
* The balance-inflation unforgeability game (`ringCTBalanceExp`, `ringCTBalanceGame`), where an
  adversary given `(a, h = alpha * g)` tries to forge a valid salted MLSAG transaction whose
  Pedersen input and output openings fail to balance for every ring position (with nonzero ring
  public keys).
* The ring-spend key-only unforgeability game (`ringCTSpendExp`, `ringCTSpendGame`), where an
  adversary given `(a, pk)` for uniform nonzero ring keys `pk i = x i * g` tries to forge a valid
  salted MLSAG signature on that ring.
* The shared memoized `H_c`-stream handler (`ringCTMemoHandler`, `ringCTMemoRun`) and its
  forking-index / forking-program helpers (`ringCTForkIndex`, `ringCTForkProg`), plus
  `combineSlice` for decoupling unfixed salt slices, used by `BalanceFork.lean` and `Anon.lean`
  to reduce to `ringCTBalanceDlogGame`, `ringCTSpendDlogGame`, and `ringCTDDHGame`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRingCT.RingCTBalanceOutput`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTBalanceOnline`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTBalanceAdversary`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTBalanceSideCond`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTBalanceExp`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTBalanceGame`.
* `Cslib.Crypto.AIROM.SaltedRingCT.RingCTSpendChallenge`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTSpendOutput`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTSpendOnline`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTSpendAdversary`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTSpendExp`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTSpendGame`.
* `Cslib.Crypto.AIROM.SaltedRingCT.ringCTMemoHandler`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTMemoRun`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTStepCtx`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTFindPos`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTForkProg`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTBalanceDlogGame`,
  `Cslib.Crypto.AIROM.SaltedRingCT.ringCTSpendDlogGame`.

## Main results

* `Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_ringCTBalanceExp`,
  `Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_ringCTSpendExp`: experiment query bounds
  (`T + 2 * n`).
* `Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_ringCTMemoRun`: query preservation for
  memoized `H_c`-stream interpretation.
* `Cslib.Crypto.AIROM.SaltedRingCT.succProbability_ringCTBalanceDlogGame_zero`,
  `Cslib.Crypto.AIROM.SaltedRingCT.succProbability_ringCTSpendDlogGame_zero`: `T = 0` sanity
  bounds (`= 0`).
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Balance-Inflation and Ring-Spend Unforgeability Games -/

/-- Candidate balance-inflation forgery: transaction, MLSAG signature, and Pedersen openings for
every ring input and transaction output. -/
public structure RingCTBalanceOutput (G M : Type) (q n k : ℕ) (Salt : Type) where
  /-- Forged transaction. -/
  tx : RingCTTx G M q n k
  /-- Candidate salted MLSAG signature. -/
  sig : RingCTSig Salt G q n
  /-- Claimed `(value, blinding)` openings of the input ring commitments. -/
  openIn : Fin n → ZMod q × ZMod q
  /-- Claimed `(value, blinding)` openings of the output commitments. -/
  openOut : Fin k → ZMod q × ZMod q

/-- Online adversary callback for the balance-inflation game (receives `(salt, blindBase)`). -/
public abbrev RingCTBalanceOnline (Salt G M : Type) (q n k : ℕ) : Type :=
  Salt × G → ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G)
    (RingCTBalanceOutput G M q n k Salt)

/-- `(S, T)`-`AI-ROM` adversary type for balance-inflation unforgeability. -/
public abbrev RingCTBalanceAdversary (Salt G M : Type) (q n k S : ℕ) : Type :=
  AIROMAdversary (RingCTDomain Salt G M q n k) G S (Salt × G) (RingCTBalanceOutput G M q n k Salt)

/-- Challenge delivered to a ring-spend unforgeability adversary: public salt and `n` honest
ring public keys `pk i = x i * g`. -/
public structure RingCTSpendChallenge (Salt G : Type) (n : ℕ) where
  /-- Per-epoch public salt. -/
  salt : Salt
  /-- Honest ring public keys. -/
  pks : Fin n → G

/-- Candidate ring-spend forgery: transaction and salted MLSAG signature. -/
public structure RingCTSpendOutput (Salt G M : Type) (q n k : ℕ) where
  /-- Forged transaction spending from the challenge ring keys. -/
  tx : RingCTTx G M q n k
  /-- Candidate salted MLSAG signature. -/
  sig : RingCTSig Salt G q n

/-- Online adversary callback for ring-spend key-only unforgeability. -/
public abbrev RingCTSpendOnline (Salt G M : Type) (q n k : ℕ) : Type :=
  RingCTSpendChallenge Salt G n → ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G)
    (RingCTSpendOutput Salt G M q n k)

/-- `(S, T)`-`AI-ROM` adversary type for ring-spend key-only unforgeability. -/
public abbrev RingCTSpendAdversary (Salt G M : Type) (q n k S : ℕ) : Type :=
  AIROMAdversary (RingCTDomain Salt G M q n k) G S
    (RingCTSpendChallenge Salt G n) (RingCTSpendOutput Salt G M q n k)

section Games

variable {q n k : ℕ} {Salt G M : Type} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G]

/-- Pure balance-inflation side condition: nonzero ring public keys, valid Pedersen openings for
all ring inputs and outputs, and strict value mismatch at every ring position. -/
@[expose] public def ringCTBalanceSideCond (g h : G)
    (out : RingCTBalanceOutput G M q n k Salt) : Bool :=
  decide ((∀ i : Fin n, (out.tx.ring i).pk ≠ 0) ∧
    (∀ i : Fin n, (out.tx.ring i).comm =
      pedersenCommit g h (out.openIn i).1 (out.openIn i).2) ∧
    (∀ j : Fin k, out.tx.outs j =
      pedersenCommit g h (out.openOut j).1 (out.openOut j).2) ∧
    (∀ i : Fin n, (out.openIn i).1 ≠ (∑ j, (out.openOut j).1) + out.tx.fee))

/-- Pure ring-spend side condition: `tx.ring` carries the challenge public keys `pks`. -/
@[expose] public def ringCTSpendSideCond (pks : Fin n → G)
    (out : RingCTSpendOutput Salt G M q n k) : Bool :=
  decide (∀ i : Fin n, (out.tx.ring i).pk = pks i)

/-- Balance-inflation unforgeability experiment: samples uniform salt `a` and nonzero trapdoor
`alpha` (`h = alpha * g`), runs `B (a, h)`, and checks `ringCTBalanceSideCond` and
`mlsagVerifyProg`. -/
@[expose] public noncomputable def ringCTBalanceExp [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [NeZero n] (g : G) (e : G ≃ ZMod q)
    (B : RingCTBalanceOnline Salt G M q n k) :
    ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let α ← ProbOracleComp.sample ($ᵗ (ZMod q)ˣ)
  let h : G := (α : ZMod q) • g
  let out ← B (a, h)
  if ringCTBalanceSideCond g h out then mlsagVerifyProg g h e a out.tx out.sig
  else pure false

/-- `AI-ROM` balance-inflation unforgeability game. -/
@[expose] public noncomputable def ringCTBalanceGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype G] [Nonempty G] [Fintype M] [DecidableEq M]
    [NeZero n] {S : ℕ} (g : G) (e : G ≃ ZMod q)
    (A : RingCTBalanceAdversary Salt G M q n k S) : Game :=
  airomGame (ringCTBalanceExp g e) A

/-- Ring-spend key-only unforgeability experiment: samples uniform salt `a` and uniform nonzero
ring secret keys `x : Fin n -> (ZMod q)^x`, sets `pks i = (x i : ZMod q) * g`, runs `B <a, pks>`,
and checks `ringCTSpendSideCond` and `mlsagVerifyProg`. -/
@[expose] public noncomputable def ringCTSpendExp [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [NeZero n] (g h : G) (e : G ≃ ZMod q)
    (B : RingCTSpendOnline Salt G M q n k) :
    ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ (Fin n → (ZMod q)ˣ))
  let pks : Fin n → G := fun i => (x i : ZMod q) • g
  let out ← B ⟨a, pks⟩
  if ringCTSpendSideCond pks out then mlsagVerifyProg g h e a out.tx out.sig
  else pure false

/-- `AI-ROM` ring-spend key-only unforgeability game. -/
@[expose] public noncomputable def ringCTSpendGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype G] [Nonempty G] [Fintype M] [DecidableEq M]
    [NeZero n] {S : ℕ} (g h : G) (e : G ≃ ZMod q)
    (A : RingCTSpendAdversary Salt G M q n k S) : Game :=
  airomGame (ringCTSpendExp g h e) A

/-- `ringCTBalanceExp` makes at most `T + 2 * n` random-oracle queries. -/
public theorem isQueryBounded_ringCTBalanceExp [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [NeZero n] {T : ℕ} (g : G) (e : G ≃ ZMod q)
    {B : RingCTBalanceOnline Salt G M q n k} (hB : ∀ c, (B c).IsQueryBounded T) :
    (ringCTBalanceExp g e B).IsQueryBounded (T + 2 * n) := by
  unfold ringCTBalanceExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 2 * n) fun a => ?_).mono (by omega)
  refine ((IsQueryBounded.sample ($ᵗ (ZMod q)ˣ)).bind (m := T + 2 * n) fun α => ?_).mono
    (by omega)
  refine (hB (a, (α : ZMod q) • g)).bind (m := 2 * n) fun out => ?_
  by_cases hs : ringCTBalanceSideCond g ((α : ZMod q) • g) out
  · simpa [hs] using isQueryBounded_mlsagVerifyProg g ((α : ZMod q) • g) e a out.tx out.sig
  · simpa [hs] using OracleComp.IsCostBounded.pure false (2 * n)

/-- `ringCTSpendExp` makes at most `T + 2 * n` random-oracle queries. -/
public theorem isQueryBounded_ringCTSpendExp [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [NeZero n] {T : ℕ} (g h : G) (e : G ≃ ZMod q)
    {B : RingCTSpendOnline Salt G M q n k} (hB : ∀ c, (B c).IsQueryBounded T) :
    (ringCTSpendExp g h e B).IsQueryBounded (T + 2 * n) := by
  unfold ringCTSpendExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 2 * n) fun a => ?_).mono (by omega)
  refine ((IsQueryBounded.sample ($ᵗ (Fin n → (ZMod q)ˣ))).bind (m := T + 2 * n) fun x =>
    ?_).mono (by omega)
  let pks : Fin n → G := fun i => (x i : ZMod q) • g
  refine (hB ⟨a, pks⟩).bind (m := 2 * n) fun out => ?_
  by_cases hs : ringCTSpendSideCond pks out
  · simp only [pks, hs]
    exact isQueryBounded_mlsagVerifyProg g h e a out.tx out.sig
  · simp only [pks, hs]
    exact OracleComp.IsCostBounded.pure false (2 * n)

end Games

/-! ### Memoized Challenge-Stream Handler and Forking Target Games -/

section MemoAndFork

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Challenge-hash input at ring step `i` when walking `(tx, sigma)` from `sigma.c0` using `hpSlice`
and `hcSlice`. -/
@[expose] public def ringCTStepCtx [NeZero n] (g h : G) (hpSlice : G → G)
    (hcSlice : RingCTChalInput G M q n k → ZMod q) (tx : RingCTTx G M q n k)
    (σ : RingCTSig Salt G q n) (i : Fin n) : RingCTChalInput G M q n k :=
  let c := mlsagWalk g h (fun p => hpSlice p.2) (fun p => hcSlice p.2)
    σ.salt tx σ.keyImage σ.sKey σ.sBal 0 σ.c0 i.val
  let coin := tx.ring i
  ⟨tx, σ.keyImage, σ.sKey i • g + c • coin.pk, σ.sKey i • hpSlice coin.pk + c • σ.keyImage,
    σ.sBal i • h + c • (coin.comm - totalOutComm g tx.outs tx.fee)⟩

/-- First table position matching `x`, if present. -/
@[expose] public def ringCTFindPos {α β : Type} [DecidableEq α] :
    List (α × β) → α → Option ℕ
  | [], _ => none
  | (a, _) :: rest, x => if a = x then some 0 else (ringCTFindPos rest x).map Nat.succ

/-- Lookup in `List (alpha x beta)` returns the entry at `ringCTFindPos`. -/
public theorem getElem?_of_ringCTFindPos {α β : Type} [DecidableEq α] {x : α} :
    ∀ {tbl : List (α × β)} {pos : ℕ}, ringCTFindPos tbl x = some pos →
      ∃ y, tbl[pos]? = some (x, y)
  | [], _, h => by simp [ringCTFindPos] at h
  | (a, b) :: rest, pos, h => by
    simp only [ringCTFindPos] at h
    split_ifs at h with ha
    · subst ha
      cases h
      exact ⟨b, rfl⟩
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p', hp', rfl⟩ := h
      exact getElem?_of_ringCTFindPos (tbl := rest) hp'

/-- `ringCTFindPos` yields the index of a member whenever `x in tbl.map Prod.fst`. -/
public theorem exists_ringCTFindPos_of_mem {α β : Type} [DecidableEq α] {x : α} :
    ∀ {tbl : List (α × β)}, x ∈ tbl.map Prod.fst → ∃ pos, ringCTFindPos tbl x = some pos
  | [], h => by simp at h
  | (a, b) :: rest, h => by
    simp only [List.map_cons, List.mem_cons] at h
    by_cases ha : a = x
    · exact ⟨0, by simp [ringCTFindPos, ha]⟩
    · have hrest : x ∈ rest.map Prod.fst := h.resolve_left (Ne.symm ha)
      obtain ⟨p', hp'⟩ := exists_ringCTFindPos_of_mem hrest
      exact ⟨p' + 1, by simp [ringCTFindPos, ha, hp']⟩

/-- Stateful handler routing salt-`a` `H_c` queries through a chronological memo table backed by a
`ZMod q`-valued challenge oracle, while answering salt-`a` `H_p` queries from `hpSlice` and
off-slice queries from `H0`. -/
@[expose] public def ringCTMemoHandler [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hpSlice : G → G)
    (d : RingCTDomain Salt G M q n k) :
    StateT (List (RingCTChalInput G M q n k × ZMod q))
      (OracleComp (fun _ : RingCTChalInput G M q n k => ZMod q)) G := fun tbl =>
  if d.1 = a then
    match d.2 with
    | .inl pk => pure (hpSlice pk, tbl)
    | .inr ctx =>
      match tbl.lookup ctx with
      | some c => pure (e.symm c, tbl)
      | none => do
        let c ← OracleComp.query (spec := fun _ : RingCTChalInput G M q n k => ZMod q) ctx
        pure (e.symm c, tbl ++ [(ctx, c)])
  else pure (H0 d, tbl)

/-- Run a deterministic oracle program against `ringCTMemoHandler` starting from the empty table. -/
@[expose] public def ringCTMemoRun [DecidableEq Salt] [DecidableEq G] [DecidableEq M] {β : Type}
    (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G) (hpSlice : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β) :
    OracleComp (fun _ : RingCTChalInput G M q n k => ZMod q)
      (β × List (RingCTChalInput G M q n k × ZMod q)) :=
  (OracleComp.interpret (ringCTMemoHandler e a H0 hpSlice) prog).run []

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem isQueryBounded_memo_aux [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    {β : Type} (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G)
    (hpSlice : G → G) :
    ∀ {m : ℕ} (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β)
      (tbl : List (RingCTChalInput G M q n k × ZMod q)),
      prog.IsQueryBounded m →
      ((OracleComp.interpret (ringCTMemoHandler e a H0 hpSlice) prog).run tbl).IsQueryBounded m
  | m, .pure x, tbl, _ => .pure (x, tbl) m
  | m, .liftBind d cont, tbl, h => by
    change OracleComp.IsCostBounded _ (.liftBind d cont) m at h
    rw [OracleComp.IsCostBounded.liftBind_iff] at h
    obtain ⟨hm1, hcont⟩ := h
    have hstep (r : RingCTDomain Salt G M q n k) :
        (ringCTMemoHandler e a H0 hpSlice r tbl).IsQueryBounded 1 := by
      rcases r with ⟨r1, r2⟩
      unfold ringCTMemoHandler
      dsimp only
      split_ifs
      · cases r2 with
        | inl pk => exact OracleComp.IsCostBounded.pure (hpSlice pk, tbl) 1
        | inr ctx =>
          dsimp only
          cases tbl.lookup ctx with
          | some c => exact OracleComp.IsCostBounded.pure (e.symm c, tbl) 1
          | none =>
            exact OracleComp.IsCostBounded.liftBind ctx _ 0
              fun c => OracleComp.IsCostBounded.pure (e.symm c, tbl ++ [(ctx, c)]) 0
      · exact OracleComp.IsCostBounded.pure (H0 (r1, r2), tbl) 1
    have hbind : ((ringCTMemoHandler e a H0 hpSlice d tbl) >>= fun s =>
        (OracleComp.interpret (ringCTMemoHandler e a H0 hpSlice) (cont s.1)).run s.2).IsQueryBounded
        (1 + (m - 1)) :=
      (hstep d).bind fun s => isQueryBounded_memo_aux e a H0 hpSlice (cont s.1) s.2 (hcont s.1)
    exact hbind.mono (by omega)

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- `ringCTMemoRun` preserves any external query bound `T`. -/
public theorem isQueryBounded_ringCTMemoRun [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    {β : Type} {T : ℕ} (e : G ≃ ZMod q) (a : Salt) (H0 : RingCTDomain Salt G M q n k → G)
    (hpSlice : G → G) {prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β}
    (hprog : prog.IsQueryBounded T) :
    (ringCTMemoRun e a H0 hpSlice prog).IsQueryBounded T :=
  isQueryBounded_memo_aux e a H0 hpSlice prog [] hprog

/-- Build the challenge-hash lookup function induced by a memo table `tbl` (falling back to `0`). -/
@[expose] public def tblToHc [DecidableEq G] [DecidableEq M]
    (tbl : List (RingCTChalInput G M q n k × ZMod q)) :
    RingCTChalInput G M q n k → ZMod q :=
  fun ctx => (tbl.lookup ctx).getD 0

/-- Given a winning output `(tx, sigma)` and memo table `tbl`, check that every ring step `i` is in
`tbl`, `i0` attains the maximum step position `pos i0`, and `i0 + 1` occurs at position `k0`. -/
@[expose] public def ringCTForkIndex [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    [NeZero n] (g h : G) (a : Salt) (hpSlice : G → G)
    (tbl : List (RingCTChalInput G M q n k × ZMod q))
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) (i₀ : Fin n) (k₀ : ℕ) : Option ℕ :=
  let hc := tblToHc tbl
  let step := ringCTStepCtx g h hpSlice hc tx σ
  if σ.salt = a ∧
      (∀ i : Fin n, (step i) ∈ tbl.map Prod.fst) ∧
      mlsagWalk g h (fun p => hpSlice p.2) (fun p => hc p.2) a tx σ.keyImage σ.sKey σ.sBal 0
        σ.c0 n = σ.c0 then
    match ringCTFindPos tbl (step i₀), ringCTFindPos tbl (step (i₀ + 1)) with
    | some j, some k1 =>
      if k1 = k₀ ∧ ∀ i : Fin n, ∃ p, ringCTFindPos tbl (step i) = some p ∧ p ≤ j then
        some j
      else none
    | _, _ => none
  else none

/-- Forking program for a fixed pair `(i0, k0)` and explicit coins `omega`: runs the adversary
through `ringCTMemoRun` and returns `ringCTForkIndex` whenever `sideCond` and all ring queries
succeed. -/
@[expose] public def ringCTForkProg [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    [NeZero n] {β : Type} (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (i₀ : Fin n) (k₀ : ℕ) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hpSlice : G → G)
    (prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β) :
    OracleComp (fun _ : RingCTChalInput G M q n k => ZMod q)
      (Option ℕ × (β × List (RingCTChalInput G M q n k × ZMod q))) := do
  let res ← ringCTMemoRun e a H0 hpSlice prog
  let pair := extractTx res.1
  let idx := if sideCond res.1 then
      ringCTForkIndex g h a hpSlice res.2 pair.1 pair.2 i₀ k₀
    else none
  pure (idx, res)

/-- `ringCTForkProg` preserves any query bound `T`. -/
public theorem isQueryBounded_ringCTForkProg [DecidableEq Salt] [DecidableEq G] [DecidableEq M]
    [NeZero n] {β : Type} {T : ℕ} (g h : G) (e : G ≃ ZMod q)
    (extractTx : β → RingCTTx G M q n k × RingCTSig Salt G q n)
    (sideCond : β → Bool) (i₀ : Fin n) (k₀ : ℕ) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hpSlice : G → G)
    {prog : OracleComp (fun _ : RingCTDomain Salt G M q n k => G) β}
    (hprog : prog.IsQueryBounded T) :
    (ringCTForkProg g h e extractTx sideCond i₀ k₀ a H0 hpSlice prog).IsQueryBounded T :=
  ((isQueryBounded_ringCTMemoRun e a H0 hpSlice hprog).bind (m := 0) fun _ =>
    .pure _ 0).mono (by omega)

/-- Trapdoor-free balance-inflation DLOG target game induced by forking `B` on `(a, h)` against
a `P`-bit-fixing oracle `O` (with `T` challenge-stream slots and uniformly chosen `(i0, k0)`). -/
@[expose] public noncomputable def ringCTBalanceDlogGame [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n] {P : ℕ}
    (g : G) (e : G ≃ ZMod q) (T : ℕ)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTBalanceOnline Salt G M q n k) : Game :=
  match T with
  | 0 => PMF.pure false
  | t + 1 =>
    (PMF.uniformOfFintype Salt).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)ˣ).bind fun α =>
    let h : G := (α : ZMod q) • g
    O.toPMF.bind fun H0 =>
    (PMF.uniformOfFintype (G → G)).bind fun hpSlice =>
    (coinLaw (B (a, h))).bind fun ω =>
    (PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
    let prog := ringCTForkProg g h e (fun o => (o.tx, o.sig)) (ringCTBalanceSideCond g h)
      i₀ k₀.val a H0 hpSlice (fixCoins (B (a, h)) ω)
    (Probability.Forking.fork (PMF.pure ())
      (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1) (fun _ => prog) ())).map
      fun res =>
        match res with
        | none => false
        | some (_, r1, r2) =>
          let ((_, o1, tbl1), _) := r1
          let ((_, o2, tbl2), _) := r2
          let c1 := mlsagWalk g h (fun p => hpSlice p.2) (fun p => tblToHc tbl1 p.2)
            a o1.tx o1.sig.keyImage o1.sig.sKey o1.sig.sBal 0 o1.sig.c0 (i₀ + 1).val
          let c2 := mlsagWalk g h (fun p => hpSlice p.2) (fun p => tblToHc tbl2 p.2)
            a o2.tx o2.sig.keyImage o2.sig.sKey o2.sig.sBal 0 o2.sig.c0 (i₀ + 1).val
          let z := mlsagExtractScalar (o1.sig.sBal (i₀ + 1)) (o2.sig.sBal (i₀ + 1)) c1 c2
          let α' := extractBalanceDlog (o1.openIn (i₀ + 1)).1 (∑ j, (o1.openOut j).1)
            o1.tx.fee (o1.openIn (i₀ + 1)).2 (∑ j, (o1.openOut j).2) z
          decide (α' • g = h)

/-- Trapdoor-free ring-spend DLOG target game induced by forking `B` on rerandomized keys
`pks i = (r i : ZMod q) * Y` (where `Y = alpha * g`) against a `P`-bit-fixing oracle `O`. -/
@[expose] public noncomputable def ringCTSpendDlogGame [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n] {P : ℕ}
    (g h : G) (e : G ≃ ZMod q) (T : ℕ)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTSpendOnline Salt G M q n k) : Game :=
  match T with
  | 0 => PMF.pure false
  | t + 1 =>
    (PMF.uniformOfFintype Salt).bind fun a =>
    (PMF.uniformOfFintype (ZMod q)ˣ).bind fun α =>
    let Y : G := (α : ZMod q) • g
    (PMF.uniformOfFintype (Fin n → (ZMod q)ˣ)).bind fun r =>
    let pks : Fin n → G := fun i => (r i : ZMod q) • Y
    O.toPMF.bind fun H0 =>
    (PMF.uniformOfFintype (G → G)).bind fun hpSlice =>
    (coinLaw (B ⟨a, pks⟩)).bind fun ω =>
    (PMF.uniformOfFintype (Fin n × Fin (t + 1))).bind fun ⟨i₀, k₀⟩ =>
    let prog := ringCTForkProg g h e (fun o => (o.tx, o.sig)) (ringCTSpendSideCond pks)
      i₀ k₀.val a H0 hpSlice (fixCoins (B ⟨a, pks⟩) ω)
    (Probability.Forking.fork (PMF.pure ())
      (fun _ => OracleComp.forkingAlgorithm (0 : ZMod q) (t + 1) (fun _ => prog) ())).map
      fun res =>
        match res with
        | none => false
        | some (_, r1, r2) =>
          let ((_, o1, tbl1), _) := r1
          let ((_, o2, tbl2), _) := r2
          let c1 := mlsagWalk g h (fun p => hpSlice p.2) (fun p => tblToHc tbl1 p.2)
            a o1.tx o1.sig.keyImage o1.sig.sKey o1.sig.sBal 0 o1.sig.c0 (i₀ + 1).val
          let c2 := mlsagWalk g h (fun p => hpSlice p.2) (fun p => tblToHc tbl2 p.2)
            a o2.tx o2.sig.keyImage o2.sig.sKey o2.sig.sBal 0 o2.sig.c0 (i₀ + 1).val
          let x := mlsagExtractScalar (o1.sig.sKey (i₀ + 1)) (o2.sig.sKey (i₀ + 1)) c1 c2
          let α' := (r (i₀ + 1) : ZMod q)⁻¹ * x
          decide (α' • g = Y)

/-- At `T = 0`, `ringCTBalanceDlogGame` has success probability `0`. -/
@[simp] public theorem succProbability_ringCTBalanceDlogGame_zero [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n] {P : ℕ}
    (g : G) (e : G ≃ ZMod q)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTBalanceOnline Salt G M q n k) :
    Game.succProbability (ringCTBalanceDlogGame g e 0 O B) = 0 := by
  simp [ringCTBalanceDlogGame, Game.succProbability]

/-- At `T = 0`, `ringCTSpendDlogGame` has success probability `0`. -/
@[simp] public theorem succProbability_ringCTSpendDlogGame_zero [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Nonempty G] [DecidableEq G] [Fintype M] [DecidableEq M] [NeZero n] {P : ℕ}
    (g h : G) (e : G ≃ ZMod q)
    (O : BitFixingOracle (RingCTDomain Salt G M q n k) G P)
    (B : RingCTSpendOnline Salt G M q n k) :
    Game.succProbability (ringCTSpendDlogGame g h e 0 O B) = 0 := by
  simp [ringCTSpendDlogGame, Game.succProbability]

end MemoAndFork

/-! ### Salt-Slice Combining -/

section CombineSlice

variable {q n k : ℕ} {Salt G M : Type}

/-- Unified oracle combining an off-slice table `H0` with fresh salt-`a` `H_p` and `H_c` slices. -/
@[expose] public noncomputable def combineSlice (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) : RingCTDomain Salt G M q n k → G :=
  Function.extend (fun u : G ⊕ RingCTChalInput G M q n k => (a, u))
    (Sum.elim hp (fun ctx => e.symm (hc ctx))) H0

/-- Evaluation of `combineSlice` on a salt-`a` hash-to-point input. -/
@[simp] public theorem combineSlice_inl (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (pk : G) :
    combineSlice e a H0 hp hc (a, .inl pk) = hp pk := by
  simpa [combineSlice] using
    (Prod.mk_right_injective a).extend_apply
      (Sum.elim hp (fun ctx => e.symm (hc ctx))) H0 (.inl pk)

/-- Evaluation of `combineSlice` on a salt-`a` challenge-hash input. -/
@[simp] public theorem combineSlice_inr (e : G ≃ ZMod q) (a : Salt)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (ctx : RingCTChalInput G M q n k) :
    combineSlice e a H0 hp hc (a, .inr ctx) = e.symm (hc ctx) := by
  simpa [combineSlice] using
    (Prod.mk_right_injective a).extend_apply
      (Sum.elim hp (fun ctx => e.symm (hc ctx))) H0 (.inr ctx)

/-- Evaluation of `combineSlice` outside salt `a`. -/
public theorem combineSlice_ne (e : G ≃ ZMod q) {a a' : Salt} (hne : a' ≠ a)
    (H0 : RingCTDomain Salt G M q n k → G) (hp : G → G)
    (hc : RingCTChalInput G M q n k → ZMod q) (u : G ⊕ RingCTChalInput G M q n k) :
    combineSlice e a H0 hp hc (a', u) = H0 (a', u) :=
  Function.extend_apply' _ _ _ fun ⟨_, hu⟩ => hne (congrArg Prod.fst hu).symm

end CombineSlice

end Cslib.Crypto.AIROM.SaltedRingCT
