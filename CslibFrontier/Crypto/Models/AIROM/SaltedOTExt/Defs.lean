/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle IKNP OT Extension: Definitions, Correctness, and Receiver Privacy

This module formalizes salted random-oracle IKNP oblivious transfer (OT) extension from `k` base
OTs of `m`-bit strings to `m` extended 1-out-of-2 OTs of `msgLen`-bit strings in the base-OT hybrid
model, using a salted random oracle `H : Salt x BitString k x Fin m -> BitString msgLen` where
coordinate `(a, x, j)` encodes `H(a, (j, x))`.

Protocol overview (public salt `a : Salt`, base-OT hybrid):
1. The receiver holds choice bits `r : Fin m -> Bool`, samples a uniform matrix
   `T : Fin m -> BitString k` (rows `t_j`), and offers the `k` base-OT pairs
   `col i b j = T j i + (b && r j)`.
2. The sender holds message pairs `X : Fin m -> Bool -> BitString msgLen`, picks a base-OT choice
   string `s : BitString k`, and receives columns `Q i = col i (s i)` (with rows `q_j`).
3. The sender outputs `ct j b = X j b + H (a, q_j + (if b then s else 0), j)`.
4. The receiver outputs `ct j (r j) + H (a, T j, j)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOTExt.SaltedOTExtDomain`: oracle domain `Salt x BitString k x Fin m`.
* `Cslib.Crypto.AIROM.SaltedOTExt.queryVec`: lift a finite family of oracle queries into
  `ProbOracleComp`.
* `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNPColumns`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNPRows`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNPSend`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNPReceive`: salted IKNP OT extension algorithms.
* `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtRecvPrivExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtRecvPrivGame`: adaptive malicious-sender receiver
  privacy experiment and `AI-ROM` game in the base-OT hybrid model.
* `Cslib.Crypto.AIROM.SaltedOTExt.saltedCRRealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedCRIdealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedCRRealGame`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedCRIdealGame`: adaptive salted random-oracle correlation
  robustness games (real-vs-random).
* `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtRealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtIdealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtRealGame`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtIdealGame`: extended-sender real-vs-random hiding
  games executing `saltedIKNPSend`.
* `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtMsgExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExtMsgGame`: extended-sender left-vs-right message
  hiding experiment and game executing `saltedIKNPSend`.

## Main results

* `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_mask_input`: key algebraic identity
  `q_j + b * s = if b = r j then T j else T j + s`.
* `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_correct`: exact extended-OT decryption correctness.
* `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_senderColumns_eq_uniform`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_receiver_privacy`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedIKNP_receiver_privacy_adv`,
  `Cslib.Crypto.AIROM.SaltedOTExt.saltedOTExt_malicious_receiver_privacy_adv`: exact
  information-theoretic receiver privacy (advantage `= 0`) against malicious senders.
* `Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedCRRealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedCRIdealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedOTExtRealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedOTExtIdealExp`,
  `Cslib.Crypto.AIROM.SaltedOTExt.isQueryBounded_saltedOTExtMsgExp`: experiment query bounds.

## References

* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], Section 3, Figure 1.
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal

/-! ### Oracle Domain and Query-Vector Helper -/

/-- Domain of the salted IKNP random oracle `H(a, (j, x))`, laid out as
`Salt x BitString k x Fin m` to align directly with salted-slice tooling. -/
public abbrev SaltedOTExtDomain (Salt : Type) (k m : ℕ) : Type :=
  Salt × BitString k × Fin m

/-- Issue a finite vector of random-oracle queries `qs : Fin m -> D` sequentially. -/
@[expose] public def queryVec {D R : Type} : ∀ {m : ℕ}, (Fin m → D) →
    ProbOracleComp (fun _ : D => R) (Fin m → R)
  | 0, _ => pure Fin.elim0
  | _ + 1, qs => do
    let head ← ProbOracleComp.query (qs 0)
    let tail ← queryVec fun j => qs j.succ
    return Fin.cons head tail

/-- `queryVec` on `m` coordinates makes at most `m` oracle queries. -/
public theorem isQueryBounded_queryVec {D R : Type} : ∀ {m : ℕ} (qs : Fin m → D),
    (queryVec (R := R) qs).IsQueryBounded m
  | 0, _ => .pure _ 0
  | m + 1, qs =>
    ((IsQueryBounded.query (qs 0)).bind (m := m) fun _ =>
      (isQueryBounded_queryVec fun j => qs j.succ).bind (m := 0) fun _ =>
        .pure _ 0).mono (by omega)

/-- Evaluating `queryVec` against a fixed oracle `H` returns `fun j => H (qs j)`. -/
@[simp] public theorem run_queryVec {D R : Type} : ∀ {m : ℕ} (qs : Fin m → D) (H : D → R),
    (queryVec qs).run (fun x => pure (H x)) = pure (fun j => H (qs j))
  | 0, _, _ => by
    simp only [queryVec, run_pure]
    exact congrArg pure (funext fun j => Fin.elim0 j)
  | _ + 1, qs, H => by
    simp only [queryVec, run_bind, run_query, run_queryVec, run_pure, pure_bind]
    exact congrArg pure (funext (Fin.cases rfl fun _ => rfl))

/-! ### Salted IKNP OT Extension Scheme and Exact Correctness -/

/-- Receiver's base-OT sender input columns: `(t^i, t^i + r)` for each base OT `i : Fin k`. -/
@[expose] public def saltedIKNPColumns {k m : ℕ} (r : Fin m → Bool) (T : Fin m → BitString k) :
    Fin k → Bool → BitString m :=
  fun i b j => T j i + (b && r j)

/-- Transpose a column matrix `Q : Fin k -> BitString m` into its `m` rows `q_j : BitString k`. -/
@[expose] public def saltedIKNPRows {k m : ℕ} (Q : Fin k → BitString m) : Fin m → BitString k :=
  fun j i => Q i j

/-- Sender's salted IKNP extended-OT message: mask `X j b` by `H (a, q_j + b * s, j)`. -/
@[expose] public def saltedIKNPSend {Salt : Type} {k m msgLen : ℕ} (a : Salt)
    (H : SaltedOTExtDomain Salt k m → BitString msgLen)
    (X : Fin m → Bool → BitString msgLen) (s : BitString k) (Q : Fin k → BitString m) :
    Fin m → Bool → BitString msgLen :=
  fun j b => X j b + H (a, if b then saltedIKNPRows Q j + s else saltedIKNPRows Q j, j)

/-- Receiver's salted IKNP decryption: unmask entry `r j` using `H (a, T j, j)`. -/
@[expose] public def saltedIKNPReceive {Salt : Type} {k m msgLen : ℕ} (a : Salt)
    (H : SaltedOTExtDomain Salt k m → BitString msgLen)
    (r : Fin m → Bool) (T : Fin m → BitString k) (ct : Fin m → Bool → BitString msgLen) :
    Fin m → BitString msgLen :=
  fun j => ct j (r j) + H (a, T j, j)

/-- Key IKNP algebraic identity: `q_j + b * s` equals `T j` when `b = r j` and `T j + s`
otherwise. -/
public theorem saltedIKNP_mask_input {k m : ℕ} (r : Fin m → Bool) (T : Fin m → BitString k)
    (s : BitString k) (j : Fin m) (b : Bool) :
    (if b then saltedIKNPRows (fun i => saltedIKNPColumns r T i (s i)) j + s
      else saltedIKNPRows (fun i => saltedIKNPColumns r T i (s i)) j) =
      if b = r j then T j else T j + s := by
  funext i
  cases b <;> cases hr : r j <;>
    simp only [saltedIKNPRows, saltedIKNPColumns, hr, ↓reduceIte, Pi.add_apply, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, Bool.true_eq_false] <;>
    cases T j i <;> cases s i <;> decide

/-- Explicit branch-wise expansion of `saltedIKNPSend` on honest base-OT columns. -/
public theorem saltedIKNPSend_eq_branches {Salt : Type} {k m msgLen : ℕ} (a : Salt)
    (H : SaltedOTExtDomain Salt k m → BitString msgLen)
    (X : Fin m → Bool → BitString msgLen) (r : Fin m → Bool) (T : Fin m → BitString k)
    (s : BitString k) (j : Fin m) (b : Bool) :
    saltedIKNPSend a H X s (fun i => saltedIKNPColumns r T i (s i)) j b =
      X j b + H (a, if b = r j then T j else T j + s, j) := by
  rw [saltedIKNPSend, saltedIKNP_mask_input]

/-- **Exact Extended-OT Correctness.** For every salt `a`, oracle `H`, message pairs `X`, receiver
choice bits `r`, matrix `T`, sender base-OT choice string `s`, and index `j`, the receiver
recovers `X j (r j)`. -/
@[simp] public theorem saltedIKNP_correct {Salt : Type} {k m msgLen : ℕ} (a : Salt)
    (H : SaltedOTExtDomain Salt k m → BitString msgLen)
    (X : Fin m → Bool → BitString msgLen) (r : Fin m → Bool) (T : Fin m → BitString k)
    (s : BitString k) (j : Fin m) :
    saltedIKNPReceive a H r T
      (saltedIKNPSend a H X s (fun i => saltedIKNPColumns r T i (s i))) j = X j (r j) := by
  simp [saltedIKNPReceive, saltedIKNPSend_eq_branches, BitString.add_cancel_right]

/-! ### Exact Information-Theoretic Receiver Privacy (Base-OT Hybrid Model) -/

/-- For fixed `r` and `s`, mapping the receiver's matrix `T` to the base-OT output columns `Q` is
a bijection. -/
private def saltedIKNPColumnsEquiv {k m : ℕ} (r : Fin m → Bool) (s : BitString k) :
    (Fin m → BitString k) ≃ (Fin k → BitString m) where
  toFun T i := saltedIKNPColumns r T i (s i)
  invFun Q j i := Q i j + (s i && r j)
  left_inv T := by
    funext j i
    simp only [saltedIKNPColumns]
    cases T j i <;> cases s i <;> cases r j <;> decide
  right_inv Q := by
    funext i j
    simp only [saltedIKNPColumns]
    cases Q i j <;> cases s i <;> cases r j <;> decide

/-- For any fixed sender choice string `s` and receiver choice vector `r`, the base-OT columns
received by the sender are identically uniform when `T` is uniform. -/
public theorem saltedIKNP_senderColumns_eq_uniform {k m : ℕ}
    (r : Fin m → Bool) (s : BitString k) :
    ProbComp.eval ((fun T i => saltedIKNPColumns r T i (s i)) <$>
        ProbComp.uniform (Fin m → BitString k)) =
      ProbComp.eval (ProbComp.uniform (Fin k → BitString m)) := by
  rw [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_uniform]
  exact Probability.PMF.uniformOfFintype_map_equiv (saltedIKNPColumnsEquiv r s)

/-- **Exact Receiver Privacy (Base-OT Hybrid).** For every malicious sender base-OT choice string
`s` and every pair of receiver choice vectors `r0, r1`, the sender's column distribution is
identical. -/
public theorem saltedIKNP_receiver_privacy {k m : ℕ}
    (s : BitString k) (r₀ r₁ : Fin m → Bool) :
    ProbComp.eval ((fun T i => saltedIKNPColumns r₀ T i (s i)) <$>
        ProbComp.uniform (Fin m → BitString k)) =
      ProbComp.eval ((fun T i => saltedIKNPColumns r₁ T i (s i)) <$>
        ProbComp.uniform (Fin m → BitString k)) := by
  rw [saltedIKNP_senderColumns_eq_uniform r₀ s, saltedIKNP_senderColumns_eq_uniform r₁ s]

/-- Any (even unbounded) sender distinguisher has advantage `0` distinguishing `r0` from `r1` for
any fixed malicious choice string `s`. -/
public theorem saltedIKNP_receiver_privacy_adv {k m : ℕ}
    (s : BitString k) (r₀ r₁ : Fin m → Bool) (D : (Fin k → BitString m) → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (ProbComp.uniform (Fin m → BitString k) >>= fun T =>
        D (fun i => saltedIKNPColumns r₀ T i (s i))))
      (ProbComp.eval (ProbComp.uniform (Fin m → BitString k) >>= fun T =>
        D (fun i => saltedIKNPColumns r₁ T i (s i)))) = 0 := by
  have hmap (r : Fin m → Bool) :
      ProbComp.eval (ProbComp.uniform (Fin m → BitString k) >>= fun T =>
        D (fun i => saltedIKNPColumns r T i (s i))) =
      (ProbComp.eval ((fun T i => saltedIKNPColumns r T i (s i)) <$>
        ProbComp.uniform (Fin m → BitString k))).bind fun Q => ProbComp.eval (D Q) := by
    rw [ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map]
    rfl
  rw [hmap r₀, hmap r₁, saltedIKNP_receiver_privacy s r₀ r₁, Game.advantage_self]

/-- Stage-1 output of a malicious adaptive sender in the base-OT hybrid receiver-privacy game. -/
public structure SaltedOTExtRecvPrivChallenge (k m : ℕ) (State : Type) where
  /-- Sender's adversarially chosen base-OT choice string `s`. -/
  senderChoice : BitString k
  /-- Left receiver choice vector `r0`. -/
  r₀ : Fin m → Bool
  /-- Right receiver choice vector `r1`. -/
  r₁ : Fin m → Bool
  /-- Private sender state passed from stage 1 to stage 2. -/
  state : State

/-- Two-stage online adversary callback for malicious-sender receiver privacy. -/
public abbrev SaltedOTExtRecvPrivOnline (Salt State : Type) (k m msgLen : ℕ) : Type :=
  Salt ⊕ (Salt × State × (Fin k → BitString m)) →
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (SaltedOTExtRecvPrivChallenge k m State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for malicious-sender receiver privacy. -/
public abbrev SaltedOTExtRecvPrivAdversary (Salt State : Type) (k m msgLen S : ℕ) : Type :=
  AIROMAdversary (SaltedOTExtDomain Salt k m) (BitString msgLen) S
    (Salt ⊕ (Salt × State × (Fin k → BitString m)))
    (SaltedOTExtRecvPrivChallenge k m State ⊕ Bool)

/-- Adaptive malicious-sender receiver privacy experiment in the base-OT hybrid model. -/
@[expose] public noncomputable def saltedOTExtRecvPrivExp {Salt State : Type}
    {k m msgLen : ℕ} [Fintype Salt] [Nonempty Salt] (side : Bool)
    (B : SaltedOTExtRecvPrivOnline Salt State k m msgLen) :
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl ch =>
    let T ← ProbOracleComp.sample ($ᵗ (Fin m → BitString k))
    let r := if side then ch.r₁ else ch.r₀
    let Q : Fin k → BitString m := fun i => saltedIKNPColumns r T i (ch.senderChoice i)
    match ← B (Sum.inr (a, ch.state, Q)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- `AI-ROM` adaptive malicious-sender receiver privacy game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedOTExtRecvPrivGame {Salt State : Type}
    {k m msgLen S : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (side : Bool)
    (A : SaltedOTExtRecvPrivAdversary Salt State k m msgLen S) : Game :=
  airomGame (saltedOTExtRecvPrivExp side) A

/-- **Exact Adaptive Malicious-Sender Receiver Privacy in `AI-ROM`.** Against any (unbounded,
arbitrary-advice, arbitrary-query) malicious sender in the base-OT hybrid model, the distinguishing
advantage between `r0` and `r1` is identically `0`. -/
public theorem saltedOTExt_malicious_receiver_privacy_adv {Salt State : Type}
    {k m msgLen S : ℕ} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : SaltedOTExtRecvPrivAdversary Salt State k m msgLen S) :
    Game.advantage (saltedOTExtRecvPrivGame false A) (saltedOTExtRecvPrivGame true A) = 0 := by
  have heq (H : SaltedOTExtDomain Salt k m → BitString msgLen) :
      ProbComp.eval ((saltedOTExtRecvPrivExp false (A.online (A.preprocess H))).run
          fun x => pure (H x)) =
        ProbComp.eval ((saltedOTExtRecvPrivExp true (A.online (A.preprocess H))).run
          fun x => pure (H x)) := by
    simp only [saltedOTExtRecvPrivExp, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun resp => ?_))
    cases resp with
    | inr g => rfl
    | inl ch =>
      have hQ (r : Fin m → Bool) :
          ProbComp.eval ((ProbOracleComp.sample ($ᵗ (Fin m → BitString k)) >>= fun T =>
              A.online (A.preprocess H)
                (.inr (a, ch.state, fun i => saltedIKNPColumns r T i (ch.senderChoice i))) >>=
                fun x => match x with | .inr g => pure g | .inl _ => pure false).run
              fun x => pure (H x)) =
            (PMF.uniformOfFintype (Fin k → BitString m)).bind
              (fun Q => ProbComp.eval
                ((A.online (A.preprocess H) (.inr (a, ch.state, Q)) >>=
                    fun x => match x with | .inr g => pure g | .inl _ => pure false).run
                  fun x => pure (H x))) := by
        have hp := saltedIKNP_senderColumns_eq_uniform r ch.senderChoice
        rw [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_uniform] at hp
        rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, ← hp, PMF.bind_map]
        rfl
      have hL := hQ ch.r₀
      have hR := hQ ch.r₁
      simpa only [Bool.false_eq_true, ↓reduceIte] using hL.trans hR.symm
  have hgame : saltedOTExtRecvPrivGame false A = saltedOTExtRecvPrivGame true A := by
    unfold saltedOTExtRecvPrivGame airomGame
    exact congrArg (PMF.bind _) (funext heq)
  rw [hgame, Game.advantage_self]

/-! ### Salted Correlation-Robustness Experiments and Games -/

/-- Stage-1 output for adaptive salted correlation robustness: `m` input rows `t` and state. -/
public structure SaltedCRChallenge (k m : ℕ) (State : Type) where
  /-- Input rows `t_j : BitString k` chosen by stage 1 (possibly adaptively). -/
  inputs : Fin m → BitString k
  /-- Private state passed from stage 1 to stage 2. -/
  state : State

/-- Two-stage online adversary callback for adaptive salted correlation robustness. -/
public abbrev SaltedCROnline (Salt State : Type) (k m msgLen : ℕ) : Type :=
  Salt ⊕ (Salt × State × (Fin m → BitString msgLen)) →
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (SaltedCRChallenge k m State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive salted correlation robustness. -/
public abbrev SaltedCRAdversary (Salt State : Type) (k m msgLen S : ℕ) : Type :=
  AIROMAdversary (SaltedOTExtDomain Salt k m) (BitString msgLen) S
    (Salt ⊕ (Salt × State × (Fin m → BitString msgLen)))
    (SaltedCRChallenge k m State ⊕ Bool)

/-- Real adaptive salted correlation-robustness experiment: returns `fun j => H(a, t_j + s, j)`
for a fresh uniform hidden offset `s`. -/
@[expose] public noncomputable def saltedCRRealExp {Salt State : Type} {k m msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (B : SaltedCROnline Salt State k m msgLen) :
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl ch =>
    let s ← ProbOracleComp.sample ($ᵗ BitString k)
    let y ← queryVec fun j => (a, ch.inputs j + s, j)
    match ← B (Sum.inr (a, ch.state, y)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- Ideal adaptive salted correlation-robustness experiment: returns fresh uniform `y`. -/
@[expose] public noncomputable def saltedCRIdealExp {Salt State : Type} {k m msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (B : SaltedCROnline Salt State k m msgLen) :
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl ch =>
    let y ← ProbOracleComp.sample ($ᵗ (Fin m → BitString msgLen))
    match ← B (Sum.inr (a, ch.state, y)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- `AI-ROM` real salted correlation-robustness game. -/
@[expose] public noncomputable def saltedCRRealGame {Salt State : Type} {k m msgLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : SaltedCRAdversary Salt State k m msgLen S) : Game :=
  airomGame saltedCRRealExp A

/-- `AI-ROM` ideal salted correlation-robustness game. -/
@[expose] public noncomputable def saltedCRIdealGame {Salt State : Type} {k m msgLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : SaltedCRAdversary Salt State k m msgLen S) : Game :=
  airomGame saltedCRIdealExp A

/-- `saltedCRRealExp` lifts a per-stage `T`-query adversary to a `(2 * T + m)`-query program. -/
public theorem isQueryBounded_saltedCRRealExp {Salt State : Type} {k m msgLen T : ℕ}
    [Fintype Salt] [Nonempty Salt] {B : SaltedCROnline Salt State k m msgLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCRRealExp B).IsQueryBounded (2 * T + m) := by
  unfold saltedCRRealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + (m + T)) fun a =>
    (hB (.inl a)).bind (m := m + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr g => exact .pure g (m + T)
  | inl ch =>
    dsimp only
    refine ((IsQueryBounded.sample ($ᵗ BitString k)).bind (m := m + T) fun s =>
      (isQueryBounded_queryVec fun j => (a, ch.inputs j + s, j)).bind (m := T) fun y => ?_).mono
      (Nat.zero_add _).le
    exact ((hB (.inr (a, ch.state, y))).bind (m := 0) fun r => by
      cases r <;> exact .pure _ 0).mono (Nat.add_zero T).le

/-- `saltedCRIdealExp` lifts a per-stage `T`-query adversary to a `(2 * T + m)`-query program. -/
public theorem isQueryBounded_saltedCRIdealExp {Salt State : Type} {k m msgLen T : ℕ}
    [Fintype Salt] [Nonempty Salt] {B : SaltedCROnline Salt State k m msgLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCRIdealExp B).IsQueryBounded (2 * T + m) := by
  unfold saltedCRIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + (m + T)) fun a =>
    (hB (.inl a)).bind (m := m + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr g => exact .pure g (m + T)
  | inl ch =>
    dsimp only
    refine ((IsQueryBounded.sample ($ᵗ (Fin m → BitString msgLen))).bind (m := T) fun y => ?_).mono
      (by omega)
    exact ((hB (.inr (a, ch.state, y))).bind (m := 0) fun r => by
      cases r <;> exact .pure _ 0).mono (Nat.add_zero T).le

/-! ### Extended-Sender Hiding Experiments and Games (`saltedIKNPSend`) -/

/-- Stage-1 output for extended-sender real-vs-random hiding. -/
public structure SaltedOTExtChallenge (k m msgLen : ℕ) (State : Type) where
  /-- Receiver's extended choice bits `r`. -/
  choice : Fin m → Bool
  /-- Receiver's base-OT row matrix `T`. -/
  rows : Fin m → BitString k
  /-- Sender plaintexts for the chosen branches `r j`. -/
  mKeep : Fin m → BitString msgLen
  /-- Sender plaintexts for the unchosen branches `!r j`. -/
  mHide : Fin m → BitString msgLen
  /-- Private state passed from stage 1 to stage 2. -/
  state : State

/-- Two-stage online adversary callback for extended-sender real-vs-random hiding. -/
public abbrev SaltedOTExtOnline (Salt State : Type) (k m msgLen : ℕ) : Type :=
  Salt ⊕ (Salt × State × (Fin m → Bool → BitString msgLen)) →
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (SaltedOTExtChallenge k m msgLen State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for extended-sender real-vs-random hiding. -/
public abbrev SaltedOTExtAdversary (Salt State : Type) (k m msgLen S : ℕ) : Type :=
  AIROMAdversary (SaltedOTExtDomain Salt k m) (BitString msgLen) S
    (Salt ⊕ (Salt × State × (Fin m → Bool → BitString msgLen)))
    (SaltedOTExtChallenge k m msgLen State ⊕ Bool)

/-- Run `saltedIKNPSend` inside `ProbOracleComp` using two `queryVec` calls of length `m`. -/
@[expose] public noncomputable def saltedIKNPSendComp {Salt : Type} {k m msgLen : ℕ}
    (a : Salt) (X : Fin m → Bool → BitString msgLen) (s : BitString k)
    (Q : Fin k → BitString m) :
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (Fin m → Bool → BitString msgLen) := do
  let p₀ ← queryVec fun j => (a, saltedIKNPRows Q j, j)
  let p₁ ← queryVec fun j => (a, saltedIKNPRows Q j + s, j)
  return fun j b => X j b + if b then p₁ j else p₀ j

/-- Running `saltedIKNPSendComp` against a fixed oracle `H` equals `pure (saltedIKNPSend ...)`. -/
@[simp] public theorem run_saltedIKNPSendComp {Salt : Type} {k m msgLen : ℕ}
    (a : Salt) (H : SaltedOTExtDomain Salt k m → BitString msgLen)
    (X : Fin m → Bool → BitString msgLen) (s : BitString k) (Q : Fin k → BitString m) :
    (saltedIKNPSendComp a X s Q).run (fun x => pure (H x)) =
      pure (saltedIKNPSend a H X s Q) := by
  simp only [saltedIKNPSendComp, run_bind, run_queryVec, run_pure, pure_bind]
  refine congrArg pure (funext fun j => funext fun b => ?_)
  cases b <;> rfl

/-- Real extended-sender hiding experiment: executes `saltedIKNPSend` on honest base-OT columns. -/
@[expose] public noncomputable def saltedOTExtRealExp {Salt State : Type} {k m msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (B : SaltedOTExtOnline Salt State k m msgLen) :
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl ch =>
    let s ← ProbOracleComp.sample ($ᵗ BitString k)
    let Q : Fin k → BitString m := fun i => saltedIKNPColumns ch.choice ch.rows i (s i)
    let X : Fin m → Bool → BitString msgLen :=
      fun j b => if b = ch.choice j then ch.mKeep j else ch.mHide j
    let ct ← saltedIKNPSendComp a X s Q
    match ← B (Sum.inr (a, ch.state, ct)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- Ideal extended-sender hiding experiment: encrypts chosen entries normally and replaces unchosen
entries with fresh uniform strings `v : Fin m -> BitString msgLen`. -/
@[expose] public noncomputable def saltedOTExtIdealExp {Salt State : Type} {k m msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (B : SaltedOTExtOnline Salt State k m msgLen) :
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl ch =>
    let pKeep ← queryVec fun j => (a, ch.rows j, j)
    let v ← ProbOracleComp.sample ($ᵗ (Fin m → BitString msgLen))
    let ct : Fin m → Bool → BitString msgLen :=
      fun j b => if b = ch.choice j then ch.mKeep j + pKeep j else v j
    match ← B (Sum.inr (a, ch.state, ct)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- `AI-ROM` extended-sender real hiding game. -/
@[expose] public noncomputable def saltedOTExtRealGame {Salt State : Type} {k m msgLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : SaltedOTExtAdversary Salt State k m msgLen S) : Game :=
  airomGame saltedOTExtRealExp A

/-- `AI-ROM` extended-sender ideal hiding game. -/
@[expose] public noncomputable def saltedOTExtIdealGame {Salt State : Type} {k m msgLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (A : SaltedOTExtAdversary Salt State k m msgLen S) : Game :=
  airomGame saltedOTExtIdealExp A

/-- Stage-1 output for extended-sender left-vs-right message hiding. -/
public structure SaltedOTExtMsgChallenge (k m msgLen : ℕ) (State : Type) where
  /-- Receiver's extended choice bits `r`. -/
  choice : Fin m → Bool
  /-- Receiver's base-OT row matrix `T`. -/
  rows : Fin m → BitString k
  /-- Sender plaintexts for the chosen branches `r j`. -/
  mKeep : Fin m → BitString msgLen
  /-- Left candidate plaintexts for the unchosen branches `!r j`. -/
  mAlt₀ : Fin m → BitString msgLen
  /-- Right candidate plaintexts for the unchosen branches `!r j`. -/
  mAlt₁ : Fin m → BitString msgLen
  /-- Private state passed from stage 1 to stage 2. -/
  state : State

/-- Two-stage online adversary callback for extended-sender left-vs-right message hiding. -/
public abbrev SaltedOTExtMsgOnline (Salt State : Type) (k m msgLen : ℕ) : Type :=
  Salt ⊕ (Salt × State × (Fin m → Bool → BitString msgLen)) →
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (SaltedOTExtMsgChallenge k m msgLen State ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for extended-sender left-vs-right message hiding. -/
public abbrev SaltedOTExtMsgAdversary (Salt State : Type) (k m msgLen S : ℕ) : Type :=
  AIROMAdversary (SaltedOTExtDomain Salt k m) (BitString msgLen) S
    (Salt ⊕ (Salt × State × (Fin m → Bool → BitString msgLen)))
    (SaltedOTExtMsgChallenge k m msgLen State ⊕ Bool)

/-- Extended-sender left-vs-right message hiding experiment executing `saltedIKNPSend`. -/
@[expose] public noncomputable def saltedOTExtMsgExp {Salt State : Type} {k m msgLen : ℕ}
    [Fintype Salt] [Nonempty Salt] (side : Bool)
    (B : SaltedOTExtMsgOnline Salt State k m msgLen) :
    ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  match ← B (Sum.inl a) with
  | Sum.inr guess => return guess
  | Sum.inl ch =>
    let s ← ProbOracleComp.sample ($ᵗ BitString k)
    let Q : Fin k → BitString m := fun i => saltedIKNPColumns ch.choice ch.rows i (s i)
    let mAlt := if side then ch.mAlt₁ else ch.mAlt₀
    let X : Fin m → Bool → BitString msgLen :=
      fun j b => if b = ch.choice j then ch.mKeep j else mAlt j
    let ct ← saltedIKNPSendComp a X s Q
    match ← B (Sum.inr (a, ch.state, ct)) with
    | Sum.inr guess => return guess
    | Sum.inl _ => return false

/-- `AI-ROM` extended-sender left-vs-right message hiding game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedOTExtMsgGame {Salt State : Type} {k m msgLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] (side : Bool)
    (A : SaltedOTExtMsgAdversary Salt State k m msgLen S) : Game :=
  airomGame (saltedOTExtMsgExp side) A

private theorem isQueryBounded_saltedIKNPSendComp {Salt : Type} {k m msgLen : ℕ}
    (a : Salt) (X : Fin m → Bool → BitString msgLen) (s : BitString k)
    (Q : Fin k → BitString m) :
    (saltedIKNPSendComp a X s Q).IsQueryBounded (2 * m) := by
  unfold saltedIKNPSendComp
  refine ((isQueryBounded_queryVec fun j => (a, saltedIKNPRows Q j, j)).bind (m := m) fun _ =>
    (isQueryBounded_queryVec fun j => (a, saltedIKNPRows Q j + s, j)).bind (m := 0) fun _ =>
      .pure _ 0).mono (by omega)

private theorem isQueryBounded_saltedIKNPSend_body {Salt State α : Type} {k m msgLen T : ℕ}
    (B : Salt ⊕ (Salt × State × (Fin m → Bool → BitString msgLen)) →
      ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) (α ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) (st : State)
    (choice : Fin m → Bool) (rows : Fin m → BitString k) (X : Fin m → Bool → BitString msgLen) :
    (ProbOracleComp.sample ($ᵗ BitString k) >>= fun s =>
      saltedIKNPSendComp a X s (fun i => saltedIKNPColumns choice rows i (s i)) >>= fun ct =>
        B (.inr (a, st, ct)) >>= Sum.elim (fun _ => pure false) pure).IsQueryBounded
      (2 * m + T) := by
  refine ((IsQueryBounded.sample ($ᵗ BitString k)).bind (m := 2 * m + T) fun s =>
    (isQueryBounded_saltedIKNPSendComp a _ s _).bind (m := T) fun ct => ?_).mono
    (Nat.zero_add _).le
  exact ((hB (.inr (a, st, ct))).bind (m := 0) fun r => by
    cases r <;> exact .pure _ 0).mono (Nat.add_zero T).le

/-- `saltedOTExtRealExp` lifts a per-stage `T`-query adversary to a `(2 * T + 2 * m)`-query
program. -/
public theorem isQueryBounded_saltedOTExtRealExp {Salt State : Type} {k m msgLen T : ℕ}
    [Fintype Salt] [Nonempty Salt] {B : SaltedOTExtOnline Salt State k m msgLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOTExtRealExp B).IsQueryBounded (2 * T + 2 * m) := by
  unfold saltedOTExtRealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + (2 * m + T)) fun a =>
    (hB (.inl a)).bind (m := 2 * m + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr g => exact .pure g (2 * m + T)
  | inl ch =>
    dsimp only
    refine (congrArg (fun p => ProbOracleComp.IsQueryBounded p (2 * m + T)) ?_).mpr
      (isQueryBounded_saltedIKNPSend_body B hB a ch.state ch.choice ch.rows
        (fun j b => if b = ch.choice j then ch.mKeep j else ch.mHide j))
    exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
      congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl)))

/-- `saltedOTExtIdealExp` lifts a per-stage `T`-query adversary to a `(2 * T + 2 * m)`-query
program. -/
public theorem isQueryBounded_saltedOTExtIdealExp {Salt State : Type} {k m msgLen T : ℕ}
    [Fintype Salt] [Nonempty Salt] {B : SaltedOTExtOnline Salt State k m msgLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOTExtIdealExp B).IsQueryBounded (2 * T + 2 * m) := by
  unfold saltedOTExtIdealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + (2 * m + T)) fun a =>
    (hB (.inl a)).bind (m := 2 * m + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr g => exact .pure g (2 * m + T)
  | inl ch =>
    refine ((isQueryBounded_queryVec fun j => (a, ch.rows j, j)).bind (m := T) fun pKeep =>
      ((IsQueryBounded.sample ($ᵗ (Fin m → BitString msgLen))).bind (m := T) fun v => ?_).mono
        (Nat.zero_add _).le).mono (by omega)
    exact ((hB (.inr (a, ch.state,
      fun j b => if b = ch.choice j then ch.mKeep j + pKeep j else v j))).bind (m := 0) fun r => by
      cases r <;> exact .pure _ 0).mono (Nat.add_zero T).le

/-- `saltedOTExtMsgExp` lifts a per-stage `T`-query adversary to a `(2 * T + 2 * m)`-query
program. -/
public theorem isQueryBounded_saltedOTExtMsgExp {Salt State : Type} {k m msgLen T : ℕ}
    [Fintype Salt] [Nonempty Salt] (side : Bool)
    {B : SaltedOTExtMsgOnline Salt State k m msgLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedOTExtMsgExp side B).IsQueryBounded (2 * T + 2 * m) := by
  unfold saltedOTExtMsgExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + (2 * m + T)) fun a =>
    (hB (.inl a)).bind (m := 2 * m + T) fun resp => ?_).mono (by omega)
  cases resp with
  | inr g => exact .pure g (2 * m + T)
  | inl ch =>
    dsimp only
    refine (congrArg (fun p => ProbOracleComp.IsQueryBounded p (2 * m + T)) ?_).mpr
      (isQueryBounded_saltedIKNPSend_body B hB a ch.state ch.choice ch.rows
        (fun j b => if b = ch.choice j then ch.mKeep j
          else (if side then ch.mAlt₁ else ch.mAlt₀) j))
    exact congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
      congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl)))

end Cslib.Crypto.AIROM.SaltedOTExt
