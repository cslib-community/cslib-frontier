/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs

/-!
# Query Bounds for Salted Random-Oracle Key-Insulated PKE

This module proves oracle query-count upper bounds for the loops and adaptive experiments defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs`, via a single generic two-phase
loop bound `isQueryBounded_kiTwoPhase`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp

section LoopBounds

variable {Salt K Period PKt R C State Req α : Type} {kLen mLen : ℕ}

/-- `kiQueryAllVecM` makes at most `m` oracle queries. -/
private theorem isQueryBounded_kiQueryAllVecM {R : Type} (derivePK : BitString kLen → PKt)
    (a : Salt) (sk : K) :
    ∀ {m : ℕ} (ts : Fin m → Period),
      (kiQueryAllVecM (R := R) derivePK a sk ts).IsQueryBounded m
  | 0, _ => .pure _ 0
  | m + 1, ts => by
    rw [kiQueryAllVecM]
    refine ((IsQueryBounded.query (Sum.inl (a, sk, ts 0))).bind (m := m) fun s0 =>
      (isQueryBounded_kiQueryAllVecM (R := R) derivePK a sk (Fin.tail ts)).bind (m := 0)
        fun _ => .pure _ 0).mono ?_
    omega

/-- `kiPublicKeyM` makes at most `Fintype.card Period` oracle queries. -/
public theorem isQueryBounded_kiPublicKeyM {Period R : Type} [Fintype Period]
    (derivePK : BitString kLen → PKt) (a : Salt) (sk : K) :
    (kiPublicKeyM (Period := Period) (R := R) derivePK a sk).IsQueryBounded
      (Fintype.card Period) := by
  rw [kiPublicKeyM]
  refine ((isQueryBounded_kiQueryAllVecM (R := R) derivePK a sk
    (Fintype.equivFin Period).symm).bind (m := 0) fun _ => .pure _ 0).mono ?_
  omega

/-- Post-challenge loop query bound when `corruptFn` makes at most `c` queries per call. -/
public theorem isQueryBounded_kiPostLoop [DecidableEq Period] {c T : ℕ}
    {corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen)}
    (hc : ∀ t, (corruptFn t).IsQueryBounded c)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (a : Salt) (pk : Period → PKt) (tStar : Period) :
    ∀ (qRem : ℕ)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      (kiPostLoop corruptFn B a pk tStar qRem last).IsQueryBounded
        ((qRem + 1) * T + qRem * c)
  | 0, last => by
    simp only [kiPostLoop]
    refine ((hB (a, pk, last)).bind (m := 0) fun act => ?_).mono ?_
    · cases act with
      | guess _ => exact .pure _ 0
      | corrupt _ _ => exact .pure _ 0
      | challenge _ _ _ => exact .pure _ 0
    · omega
  | q' + 1, last => by
    rw [kiPostLoop]
    refine ((hB (a, pk, last)).bind (m := (q' + 1) * T + q' * c + c) fun act => ?_).mono ?_
    · cases act with
      | guess _ => exact .pure _ _
      | challenge _ _ _ => exact .pure _ _
      | corrupt t st =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_kiPostLoop hc hB a pk tStar q'
            (some (st, Sum.inl none))).mono (by omega)
        · refine ((hc t).bind fun sk_t =>
            isQueryBounded_kiPostLoop hc hB a pk tStar q'
              (some (st, Sum.inl (some sk_t)))).mono ?_
          omega
    · ring_nf
      omega

/-- Pre-challenge loop query bound when `corruptFn` makes at most `c` queries per call. -/
public theorem isQueryBounded_kiPreLoop [DecidableEq Period] {c T : ℕ}
    {corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen)}
    (hc : ∀ t, (corruptFn t).IsQueryBounded c)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (a : Salt) (pk : Period → PKt) :
    ∀ (n : ℕ) (corr : Finset Period)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      (kiPreLoop corruptFn B a pk n corr last).IsQueryBounded ((n + 1) * T + n * c)
  | 0, _, last => by
    rw [kiPreLoop]
    refine ((hB (a, pk, last)).bind (m := 0) fun act => ?_).mono ?_
    · cases act with
      | challenge _ _ _ =>
        dsimp only
        split_ifs
        · exact .pure _ 0
        · exact .pure _ 0
      | _ => exact .pure _ 0
    · omega
  | n' + 1, corr, last => by
    rw [kiPreLoop]
    refine ((hB (a, pk, last)).bind (m := (n' + 1) * T + n' * c + c) fun act => ?_).mono ?_
    · cases act with
      | guess _ => exact .pure _ _
      | challenge _ _ _ =>
        dsimp only
        split_ifs
        · exact .pure _ _
        · exact .pure _ _
      | corrupt t st =>
        refine ((hc t).bind fun sk_t =>
          isQueryBounded_kiPreLoop hc hB a pk n' (insert t corr)
            (some (st, Sum.inl (some sk_t)))).mono ?_
        omega
    · ring_nf
      omega

/-- Generic two-phase loop query bound covering `kiPreLoop` followed by a continuation. -/
public theorem isQueryBounded_kiTwoPhase [DecidableEq Period] {c T extra : ℕ}
    {corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen)}
    (hc : ∀ t, (corruptFn t).IsQueryBounded c)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (a : Salt) (pk : Period → PKt)
    (halt : Bool → ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) α)
    (hhalt : ∀ b, (halt b).IsQueryBounded 0)
    (post : ℕ → Period → Req → State →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) α)
    (hpost : ∀ qRem t req st, (post qRem t req st).IsQueryBounded
      ((qRem + 1) * T + qRem * c + extra)) :
    ∀ (n : ℕ) (corr : Finset Period)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      IsQueryBounded ((kiPreLoop corruptFn B a pk n corr last).bind fun res =>
        match res with
        | Sum.inl b => halt b
        | Sum.inr (qRem, t, req, st) => post qRem t req st)
        ((n + 2) * T + n * c + extra)
  | 0, _, last => by
    change IsQueryBounded (kiPreLoop corruptFn B a pk 0 _ last >>= _) _
    rw [kiPreLoop, bind_assoc]
    refine ((hB (a, pk, last)).bind (m := T + extra) fun act => ?_).mono ?_
    · cases act with
      | guess b => exact (hhalt b).mono (Nat.zero_le _)
      | corrupt _ _ => exact (hhalt false).mono (Nat.zero_le _)
      | challenge t req st =>
        dsimp only
        split_ifs
        · exact (hhalt false).mono (Nat.zero_le _)
        · exact (hpost 0 t req st).mono (by omega)
    · omega
  | n' + 1, corr, last => by
    change IsQueryBounded (kiPreLoop corruptFn B a pk (n' + 1) corr last >>= _) _
    rw [kiPreLoop, bind_assoc]
    refine ((hB (a, pk, last)).bind (m := (n' + 2) * T + (n' + 1) * c + extra) fun act => ?_).mono
      ?_
    · cases act with
      | guess b => exact (hhalt b).mono (Nat.zero_le _)
      | challenge t req st =>
        dsimp only
        split_ifs
        · exact (hhalt false).mono (Nat.zero_le _)
        · refine (hpost (n' + 1) t req st).mono ?_
          ring_nf
          omega
      | corrupt t st =>
        dsimp only
        rw [bind_assoc]
        refine ((hc t).bind fun sk_t =>
          isQueryBounded_kiTwoPhase hc hB a pk halt hhalt post hpost n' (insert t corr)
            (some (st, Sum.inl (some sk_t)))).mono ?_
        ring_nf
        omega
    · ring_nf
      omega

private theorem isQueryBounded_kiTwoPhaseAt [DecidableEq Period] {T : ℕ}
    (g : Period → BitString kLen)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (a : Salt) (pk : Period → PKt) (t0 : Period)
    (post : ℕ → Req → State →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool)
    (hpost : ∀ qRem req st, (post qRem req st).IsQueryBounded ((qRem + 1) * T)) :
    ∀ (n : ℕ)
      (last : Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))),
      IsQueryBounded ((kiPreLoopAt g B a pk t0 n last).bind fun res =>
        match res with
        | Sum.inl _ => pure false
        | Sum.inr (qRem, req, st) => post qRem req st) ((n + 2) * T)
  | 0, last => by
    change IsQueryBounded (kiPreLoopAt g B a pk t0 0 last >>= _) _
    rw [kiPreLoopAt, bind_assoc]
    refine ((hB (a, pk, last)).bind (m := T) fun act => ?_).mono ?_
    · cases act with
      | guess _ => exact .pure _ _
      | corrupt _ _ => exact .pure _ _
      | challenge t req st =>
        dsimp only
        split_ifs
        · exact (hpost 0 req st).mono (by omega)
        · exact .pure _ _
    · omega
  | n' + 1, last => by
    change IsQueryBounded (kiPreLoopAt g B a pk t0 (n' + 1) last >>= _) _
    rw [kiPreLoopAt, bind_assoc]
    refine ((hB (a, pk, last)).bind (m := (n' + 2) * T) fun act => ?_).mono ?_
    · cases act with
      | guess _ => exact .pure _ _
      | challenge t req st =>
        dsimp only
        split_ifs
        · refine (hpost (n' + 1) req st).mono ?_
          ring_nf
          omega
        · exact .pure _ _
      | corrupt t st =>
        dsimp only
        split_ifs
        · exact .pure _ _
        · refine (isQueryBounded_kiTwoPhaseAt g hB a pk t0 post hpost n'
            (some (st, Sum.inl (some (g t))))).mono ?_
          omega
    · ring_nf
      omega

/-- Query bound for `kiRealBody` given a `c`-query corruption handler and `T`-query adversary. -/
public theorem isQueryBounded_kiRealBody [DecidableEq Period] {c T : ℕ}
    (f : PKt → R → C) (hm : mLen ≤ kLen) (sel : Req → BitString mLen)
    {corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen)}
    (hc : ∀ t, (corruptFn t).IsQueryBounded c)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R) :
    (kiRealBody f hm sel corruptFn B q a pk r).IsQueryBounded ((q + 2) * T + q * c + 1) :=
  isQueryBounded_kiTwoPhase hc hB a pk pure (fun b => .pure b 0)
    (fun qRem tStar req st =>
      ProbOracleComp.query (Sum.inr (a, tStar, pk tStar, r)) >>= fun pad =>
        kiPostLoop corruptFn B a pk tStar qRem
          (some (st, Sum.inr ⟨tStar, f (pk tStar) r, sel req + truncBits hm pad⟩)))
    (fun qRem tStar _ _ => by
      refine ((IsQueryBounded.query _).bind fun _ =>
        isQueryBounded_kiPostLoop hc hB a pk tStar qRem _).mono ?_
      omega)
    q ∅ none

/-- Query bound for `kiBlindBody` (no challenge oracle query). -/
public theorem isQueryBounded_kiBlindBody [DecidableEq Period] {c T : ℕ}
    (f : PKt → R → C)
    {corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen)}
    (hc : ∀ t, (corruptFn t).IsQueryBounded c)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R) (u : BitString mLen) :
    (kiBlindBody f corruptFn B q a pk r u).IsQueryBounded ((q + 2) * T + q * c) :=
  isQueryBounded_kiTwoPhase (extra := 0) hc hB a pk pure (fun b => .pure b 0)
    (fun qRem tStar _ st =>
      kiPostLoop corruptFn B a pk tStar qRem (some (st, Sum.inr ⟨tStar, f (pk tStar) r, u⟩)))
    (fun qRem tStar _ _ => isQueryBounded_kiPostLoop hc hB a pk tStar qRem _)
    q ∅ none

end LoopBounds

section RealExperimentBounds

variable {Salt K Period PKt R C State Req : Type} {kLen mLen T : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
  [Fintype Period] [DecidableEq Period] [Fintype R] [Nonempty R]

/-- `kiRealSelExp` lifts a per-call `T`-query adversary to `|Period| + q + 1 + (q + 2) * T`
oracle queries. -/
public theorem isQueryBounded_kiRealSelExp
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiRealSelExp derivePK f hm sel q B).IsQueryBounded
      (Fintype.card Period + q + 1 + (q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
        (isQueryBounded_kiPublicKeyM (R := R) derivePK a sk).bind fun pk =>
          isQueryBounded_kiRealBody f hm sel (fun t => IsQueryBounded.query (Sum.inl (a, sk, t)))
            hB q a pk r).mono ?_
  omega

/-- `kiRealExp` lifts a per-call `T`-query adversary to `|Period| + q + 1 + (q + 2) * T`
oracle queries. -/
public theorem isQueryBounded_kiRealExp
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiRealExp derivePK f hm q B).IsQueryBounded (Fintype.card Period + q + 1 + (q + 2) * T) :=
  isQueryBounded_kiRealSelExp derivePK f hm id q hB

/-- `kiLRExp` lifts a per-call `T`-query adversary to `|Period| + q + 1 + (q + 2) * T`
oracle queries. -/
public theorem isQueryBounded_kiLRExp
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (side : Bool) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiLRExp derivePK f hm side q B).IsQueryBounded
      (Fintype.card Period + q + 1 + (q + 2) * T) :=
  isQueryBounded_kiRealSelExp derivePK f hm _ q hB

end RealExperimentBounds

section BlindExperimentBounds

variable {Salt K Period PKt R C State Req : Type} {kLen mLen T : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype Period] [DecidableEq Period]

/-- `kiIdealExp` lifts a per-call `T`-query adversary to `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiIdealExp [Fintype R] [Nonempty R]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiIdealExp derivePK f q B).IsQueryBounded ((q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Period → BitString kLen))).bind fun g =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
        (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
          isQueryBounded_kiBlindBody f (fun _ => .pure _ 0) hB q a (fun t => derivePK (g t)) r
            u).mono ?_
  omega

/-- `kiUniformExp` lifts a per-call `T`-query adversary to `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiUniformExp [Fintype C] [Nonempty C]
    (derivePK : BitString kLen → PKt) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiUniformExp derivePK q B).IsQueryBounded ((q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Period → BitString kLen))).bind fun g =>
      (IsQueryBounded.sample ($ᵗ C)).bind fun y =>
        (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
          isQueryBounded_kiTwoPhase (extra := 0) (fun _ => .pure _ 0) hB a
            (fun t => derivePK (g t)) pure (fun b => .pure b 0)
            (fun qRem tStar _ st =>
              kiPostLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) tStar qRem
                (some (st, Sum.inr ⟨tStar, y, u⟩)))
            (fun qRem tStar _ _ => isQueryBounded_kiPostLoop (fun _ => .pure _ 0) hB a _ tStar
              qRem _)
            q ∅ none).mono ?_
  omega

/-- `kiSeedHitExp` lifts a per-call `T`-query adversary to `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiSeedHitExp [Fintype R] [Nonempty R]
    [DecidableEq Salt] [DecidableEq R]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiSeedHitExp derivePK f q B).IsQueryBounded ((q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Period → BitString kLen))).bind fun g =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
        (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
          (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
            (isQueryBounded_kiBlindBody f (fun _ => .pure _ 0) hB q a
              (fun t => derivePK (g t)) r u) []).bind fun _ => .pure _ 0).mono ?_
  omega

/-- `kiPostHitExp` lifts a per-call `T`-query adversary to `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiPostHitExp [Fintype R] [Nonempty R]
    [DecidableEq Salt] [DecidableEq R]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiPostHitExp derivePK f q B).IsQueryBounded ((q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Period → BitString kLen))).bind fun g =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
        (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
          isQueryBounded_kiTwoPhase (extra := 0) (fun _ => .pure _ 0) hB a
            (fun t => derivePK (g t)) (fun _ => pure false) (fun _ => .pure _ 0)
            (fun qRem tStar _ st =>
              (simulateState logHandler
                (kiPostLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) tStar qRem
                  (some (st, Sum.inr ⟨tStar, f (derivePK (g tStar)) r, u⟩)))).run [] >>= fun _ =>
                pure _)
            (fun qRem tStar _ _ => by
              refine ((simulateState_isQueryBounded logHandler isQueryBounded_logHandler
                (isQueryBounded_kiPostLoop (fun _ => .pure _ 0) hB a _ tStar qRem _) []).bind
                fun _ => .pure _ 0).mono ?_
              omega)
            q ∅ none).mono ?_
  omega

/-- `kiInvertExp` lifts a per-call `T`-query adversary to `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiInvertExp [Fintype R] [Nonempty R]
    [DecidableEq Salt] [DecidableEq C]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiInvertExp derivePK f q B).IsQueryBounded ((q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Period → BitString kLen))).bind fun g =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
        (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
          (simulateState_isQueryBounded logHandler isQueryBounded_logHandler
            (isQueryBounded_kiTwoPhase (extra := 0) (fun _ => .pure _ 0) hB a
              (fun t => derivePK (g t)) (fun _ => pure none) (fun _ => .pure _ 0)
              (fun qRem tStar _ st =>
                kiPostLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) tStar qRem
                  (some (st, Sum.inr ⟨tStar, f (derivePK (g tStar)) r, u⟩)) >>= fun _ =>
                  pure (some tStar))
              (fun qRem tStar _ _ => by
                refine ((isQueryBounded_kiPostLoop (fun _ => .pure _ 0) hB a _ tStar qRem _).bind
                  fun _ => .pure _ 0).mono ?_
                omega)
              q ∅ none) []).bind (m := 0) fun ⟨optT, log⟩ => by
            cases optT with
            | none => exact .pure _ 0
            | some _ =>
              dsimp only
              cases log.findSome? _ <;> exact .pure _ 0).mono ?_
  omega

/-- `kiPostInvertExp` lifts a per-call `T`-query adversary to `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiPostInvertExp [Fintype R] [Nonempty R]
    [DecidableEq Salt] [DecidableEq C]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiPostInvertExp derivePK f q B).IsQueryBounded ((q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Period → BitString kLen))).bind fun g =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
        (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
          isQueryBounded_kiTwoPhase (extra := 0) (fun _ => .pure _ 0) hB a
            (fun t => derivePK (g t)) (fun _ => pure false) (fun _ => .pure _ 0)
            (fun qRem tStar _ st =>
              (simulateState logHandler
                (kiPostLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) tStar qRem
                  (some (st, Sum.inr ⟨tStar, f (derivePK (g tStar)) r, u⟩)))).run [] >>=
                fun (_, log) =>
                  match log.findSome? fun (dom, _) => match dom with
                    | Sum.inr (a', _, _, r') =>
                      if a' = a ∧ f (derivePK (g tStar)) r' = f (derivePK (g tStar)) r then some r'
                      else none
                    | Sum.inl _ => none with
                  | some r' => pure (decide (f (derivePK (g tStar)) r' = f (derivePK (g tStar)) r))
                  | none => pure false)
            (fun qRem tStar _ _ => by
              refine ((simulateState_isQueryBounded logHandler isQueryBounded_logHandler
                (isQueryBounded_kiPostLoop (fun _ => .pure _ 0) hB a _ tStar qRem _) []).bind
                (m := 0) fun ⟨_, log⟩ => by
                  dsimp only
                  cases log.findSome? _ <;> exact .pure _ 0).mono ?_
              omega)
            q ∅ none).mono ?_
  omega

/-- `kiSinglePeriodOWFExp` lifts a per-call `T`-query adversary to `(q + 2) * T` oracle queries. -/
public theorem isQueryBounded_kiSinglePeriodOWFExp [Fintype R] [Nonempty R]
    [Nonempty Period] [DecidableEq Salt] [DecidableEq C]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    {B : KIOnline Salt K Period PKt R C State Req kLen mLen}
    (hB : ∀ obs, (B obs).IsQueryBounded T) :
    (kiSinglePeriodOWFExp derivePK f q B).IsQueryBounded ((q + 2) * T) := by
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Period)).bind fun t0 =>
      (IsQueryBounded.sample ($ᵗ BitString kLen)).bind fun sStar =>
        (IsQueryBounded.sample ($ᵗ (Period → BitString kLen))).bind fun g =>
          (IsQueryBounded.sample ($ᵗ R)).bind fun r =>
            (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
              isQueryBounded_kiTwoPhaseAt g hB a
                (fun t => if t = t0 then derivePK sStar else derivePK (g t)) t0
                (fun qRem _ st =>
                  (simulateState logHandler
                    (kiPostLoop (fun t => pure (g t)) B a
                      (fun t => if t = t0 then derivePK sStar else derivePK (g t)) t0 qRem
                      (some (st, Sum.inr ⟨t0, f (derivePK sStar) r, u⟩)))).run [] >>=
                    fun (_, log) =>
                      match log.findSome? fun (dom, _) => match dom with
                        | Sum.inr (a', _, _, r') =>
                          if a' = a ∧ f (derivePK sStar) r' = f (derivePK sStar) r then some r'
                          else none
                        | Sum.inl _ => none with
                      | some r' =>
                        pure (decide (f (derivePK sStar) r' = f (derivePK sStar) r))
                      | none => pure false)
                (fun qRem _ _ => by
                  refine ((simulateState_isQueryBounded logHandler isQueryBounded_logHandler
                    (isQueryBounded_kiPostLoop (fun _ => .pure _ 0) hB a _ t0 qRem _) []).bind
                    (m := 0) fun ⟨_, log⟩ => by
                      dsimp only
                      cases log.findSome? _ <;> exact .pure _ 0).mono ?_
                  omega)
                q none).mono ?_
  omega

end BlindExperimentBounds

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
