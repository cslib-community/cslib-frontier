/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Propositional.CSP.ToOneHotCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time one-hot CNF compilation for fixed-arity finite-domain CSPs

Native polynomial-time certificates for `Cslib.Logic.PL.CSP.toOneHotCNFBounded`, shared by
fine-grained `#CSP` counting reductions and unique-solution CSP (`UCSP`) reductions without
coupling `Problems/CSP/` to `FineGrained/`.

## Main results

* `Cslib.Complexity.CSP.computableInPolyTime_toOneHotCNFBounded_of_forall`: polynomial-time
  bounded one-hot CNF compilation whenever relation evaluation on tuples of length `≤ k` is
  polynomial-time.
* `Cslib.Complexity.CSP.computableInPolyTime_toOneHotCNFBounded_of_finite`: specialization to
  any fixed finite relation alphabet.
-/

public section

namespace Cslib.Complexity.CSP

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM ComputableInPolyTime

variable {Rel : Type}

@[local fun_prop]
private theorem computableInPolyTime_forbidOneHot (q : ℕ) (ts : List (Fin q)) :
    ComputableInPolyTime (fun vs : List ℕ => forbidOneHotClause q vs ts)
      (encList encNat) (encClause encNat) := by
  induction ts with
  | nil =>
    exact (const (encOut := encClause encNat) []).of_enc_eq fun _ => by simp [forbidOneHotClause]
  | cons a ts ih =>
    have : ComputableInPolyTime (fun vs : List ℕ => vs.getD 0 0) (encList encNat) encNat :=
      listGetD_binary 0 (id' (encIn := encList encNat)) (const 0)
    refine (show ComputableInPolyTime
        (fun vs : List ℕ => if decide (vs.length = 0) then [] else
          (vs.getD 0 0 * q + a.val, false) :: forbidOneHotClause q vs.tail ts)
        (encList encNat) (encClause encNat) by polytime).of_enc_eq fun vs =>
      congrArg (encClause encNat) (by cases vs <;> simp [forbidOneHotClause])

private theorem computableInPolyTime_toOneHotCNFAt (encRel : Rel ↪ List Bool) (q r : ℕ)
    (sem : Rel → List (Fin q) → Bool)
    (hsem : ∀ ts ∈ finTuples q r,
      ComputableInPolyTime (fun R : Rel => sem R ts) encRel encBool) :
    ComputableInPolyTime
      (fun c : Constraint Rel ℕ =>
        ((finTuples q r).filter fun ts => !sem c.rel ts).map (forbidOneHotClause q c.scope))
      (encConstraint encRel encNat) (encCNFOver encNat) :=
  mapFilterConst (finTuples q r)
    (test := fun (c : Constraint Rel ℕ) (ts : List (Fin q)) => !sem c.rel ts)
    (f := fun (c : Constraint Rel ℕ) (ts : List (Fin q)) => forbidOneHotClause q c.scope ts)
    (fun ts hts => by
      have := hsem ts hts
      fun_prop)
    fun ts _ => by fun_prop

private theorem computableInPolyTime_constraintToOneHotCNFBounded
    (encRel : Rel ↪ List Bool) (q k : ℕ) (sem : Rel → List (Fin q) → Bool)
    (hsem : ∀ ts : List (Fin q), ts.length ≤ k →
      ComputableInPolyTime (fun R : Rel => sem R ts) encRel encBool) :
    ComputableInPolyTime (Constraint.toOneHotCNFBounded q k sem)
      (encConstraint encRel encNat) (encCNFOver encNat) := by
  induction k with
  | zero =>
    refine (ComputableInPolyTime.ite (c := fun c : Constraint Rel ℕ => decide (c.scope.length = 0))
      (by polytime) (computableInPolyTime_toOneHotCNFAt encRel q 0 sem
        fun ts hts => hsem ts (by simp [mem_finTuples.mp hts])) (const [])).of_enc_eq fun c => ?_
    by_cases h : c.scope.length = 0 <;>
      simp [Constraint.toOneHotCNFBounded, Constraint.toOneHotCNF, h]
  | succ k ih =>
    refine (ComputableInPolyTime.ite
      (c := fun c : Constraint Rel ℕ => decide (c.scope.length = k + 1)) (by polytime)
      (computableInPolyTime_toOneHotCNFAt encRel q (k + 1) sem
        fun ts hts => hsem ts (by simp [mem_finTuples.mp hts]))
      (ih fun ts hts => hsem ts (hts.trans (Nat.le_succ k)))).of_enc_eq fun c => ?_
    simp only [Constraint.toOneHotCNFBounded, Constraint.toOneHotCNF]
    by_cases h1 : c.scope.length = k + 1
    · simp [h1]
    · simp [h1, show (c.scope.length ≤ k + 1) ↔ (c.scope.length ≤ k) by omega]

/-- Compiling `(N, F)` (with `N` in unary and `F : CSP Rel ℕ` in binary-variable framing) to
`CSP.toOneHotCNFBounded q k N F sem` is polynomial-time whenever `fun R => sem R ts` is
polynomial-time on tuples of length `≤ k`. -/
theorem computableInPolyTime_toOneHotCNFBounded_of_forall (encRel : Rel ↪ List Bool) (q k : ℕ)
    (sem : Rel → List (Fin q) → Bool)
    (hsem : ∀ ts : List (Fin q), ts.length ≤ k →
      ComputableInPolyTime (fun R : Rel => sem R ts) encRel encBool) :
    ComputableInPolyTime
      (fun p : ℕ × CSP Rel ℕ => toOneHotCNFBounded q k p.1 p.2 sem)
      (encProd encUnary (encCSP encRel encNat)) (encCNFOver encNat) := by
  have := computableInPolyTime_constraintToOneHotCNFBounded encRel q k sem hsem
  polytime [toOneHotCNFBounded]

/-- Over a finite relation alphabet `Rel`, `CSP.toOneHotCNFBounded q k` is polynomial-time. -/
theorem computableInPolyTime_toOneHotCNFBounded_of_finite [Finite Rel]
    (encRel : Rel ↪ List Bool) (q k : ℕ) (sem : Rel → List (Fin q) → Bool) :
    ComputableInPolyTime
      (fun p : ℕ × CSP Rel ℕ => toOneHotCNFBounded q k p.1 p.2 sem)
      (encProd encUnary (encCSP encRel encNat)) (encCNFOver encNat) :=
  computableInPolyTime_toOneHotCNFBounded_of_forall encRel q k sem fun _ _ => of_finite _

end Cslib.Complexity.CSP
