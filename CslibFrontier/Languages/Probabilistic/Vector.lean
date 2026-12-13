/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Tactic.PMFSwap

/-!
# Collecting runs in finite tuples and vectors

`OracleComp.pi` collects successive runs of a dependent family of oracle computations indexed by
`Fin m`, in index order, and `OracleComp.piRestrict` runs only the coordinates belonging to a
subset `I : Finset (Fin m)`. `OracleComp.replicateFin` is the homogeneous specialization of
`OracleComp.pi` to a single repeated program. Listing its coordinates gives the existing
list-valued repetition program `OracleComp.replicate`; closed `ProbComp` runs draw independent
values with the product distribution `PMF.pi`.

## Main definitions

* `Cslib.OracleComp.pi`: collect successive runs of a dependent family over `Fin m`.
* `Cslib.OracleComp.piRestrict`: run only the coordinates in a subset `I : Finset (Fin m)`.
* `Cslib.OracleComp.replicateFin`: collect successive runs of one program in a length-indexed
  vector (`pi (fun _ => program)`).

## Main results

* `Cslib.OracleComp.replicateFin_eq_pi`: `replicateFin` is the constant-family specialization of
  `pi`.
* `Cslib.OracleComp.map_ofFn_replicateFin`: agreement with list-valued repetition.
* `Cslib.OracleComp.map_ofFn_pi`: listing a non-dependent tuple is a list traversal `List.mapM`.
* `Cslib.OracleComp.mem_supportWith_pi_iff`: the possible results of `pi` over any interface are
  coordinatewise.
* `Cslib.ProbComp.mem_support_pi_iff`, `Cslib.ProbComp.mem_support_replicateFin_iff`: its special
  case for closed programs, even for infinite types.
* `Cslib.OracleComp.evalWith_pi_eq_piFin`, `Cslib.ProbComp.eval_pi_eq_piFin`: dependent `pi`
  evaluates to `PMF.piFin` without finiteness assumptions on the coordinate types.
* `Cslib.ProbComp.eval_pi_map_ofFn`: homogeneous `pi` agrees with `(List.finRange m).mapM` under
  `List.ofFn`.
* `Cslib.ProbComp.eval_pi`, `Cslib.ProbComp.eval_replicateFin`: independent finite coordinates have
  the product law `PMF.pi`.
* `Cslib.ProbComp.eval_pi_uniform`: independent uniform coordinates are uniform on the tuple.
* `Cslib.ProbComp.eval_pi_map`, `Cslib.ProbComp.eval_replicateFin_map_coords`: coordinatewise maps
  commute with `pi` and `replicateFin`.
* `Cslib.ProbComp.eval_bind_pi_update_of`, `Cslib.ProbComp.eval_bind_pi_update`: replacing one
  coordinate of `pi programs` by a fresh draw from `p'` (or its own program) evaluates to
  `pi (Function.update programs j p')`.
* `Cslib.ProbComp.eval_bind_restrict_pi`, `Cslib.ProbComp.eval_map_restrict_pi`: restricting
  `eval (pi programs)` to `I : Finset (Fin m)` runs only the programs in `I`.
* `Cslib.ProbComp.eval_replicateFin_map`: list-valued encodings preserve the joint law.
* `Cslib.ProbComp.eval_replicateFin_of_uniformList`: a flat fair-bit seed supplies every run.

## References

This is the finite-tuple interface to `OracleComp.replicate` and its product-distribution laws.
-/

@[expose] public section

namespace Cslib

namespace OracleComp

universe u v

variable {Query : Type u} {spec : OracleSpec.{u, v} Query} {α : Type v}

/-- Collect successive runs of a dependent family of oracle computations over `Fin m`, in
execution order (`0, 1, …, m - 1`). -/
def pi : {m : ℕ} → {α : Fin m → Type v} →
    ((i : Fin m) → OracleComp spec (α i)) → OracleComp spec ((i : Fin m) → α i)
  | 0, _, _ => pure (fun i => i.elim0)
  | m + 1, _, programs =>
    programs 0 >>= fun first => Fin.cons first <$> pi (fun i : Fin m => programs i.succ)

/-- Running an empty dependent tuple of oracle computations returns `fun i => i.elim0`. -/
@[simp] theorem pi_zero {α : Fin 0 → Type v}
    (programs : (i : Fin 0) → OracleComp spec (α i)) :
    pi programs = pure (fun i => i.elim0) := rfl

/-- Running a nonempty dependent tuple of oracle computations runs coordinate `0` and prepends its
result to the remaining coordinates. -/
theorem pi_succ {m : ℕ} {α : Fin (m + 1) → Type v}
    (programs : (i : Fin (m + 1)) → OracleComp spec (α i)) :
    pi programs =
      (programs 0 >>= fun first => Fin.cons first <$> pi (fun i : Fin m => programs i.succ)) := rfl

/-- Run the programs in a subset `I : Finset (Fin m)` in index order, returning a dependent tuple
on `I` without running programs outside `I`. -/
def piRestrict : {m : ℕ} → {α : Fin m → Type v} → (I : Finset (Fin m)) →
    ((i : I) → OracleComp spec (α i.val)) → OracleComp spec ((i : I) → α i.val)
  | 0, _, _, _ => pure (fun i => i.val.elim0)
  | m + 1, α, I, programs =>
    let I' : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.succ ∈ I)
    let restProg : (j : I') → OracleComp spec (α j.val.succ) :=
      fun j => programs ⟨j.val.succ, (Finset.mem_filter.mp j.property).2⟩
    if h0 : (0 : Fin (m + 1)) ∈ I then do
      let first ← programs ⟨0, h0⟩
      (fun (rest : (j : I') → α j.val.succ) (i : I) =>
        Fin.cases
          (motive := fun k => k ∈ I → α k)
          (fun _ => first)
          (fun j hj => rest ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
          i.val i.property) <$> piRestrict (α := fun k => α k.succ) I' restProg
    else
      (fun (rest : (j : I') → α j.val.succ) (i : I) =>
        Fin.cases
          (motive := fun k => k ∈ I → α k)
          (fun hk => (h0 hk).elim)
          (fun j hj => rest ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
          i.val i.property) <$> piRestrict (α := fun k => α k.succ) I' restProg

/-- Collect successive runs as a length-indexed vector, in execution order. -/
def replicateFin (count : ℕ) (program : OracleComp spec α) : OracleComp spec (Fin count → α) :=
  pi (fun _ : Fin count => program)

/-- `replicateFin` is the constant-family specialization of `pi`. -/
theorem replicateFin_eq_pi (count : ℕ) (program : OracleComp spec α) :
    replicateFin count program = pi (fun _ : Fin count => program) := rfl

/-- Zero repetitions of `program` return `Fin.elim0`. -/
@[simp] theorem replicateFin_zero (program : OracleComp spec α) :
    replicateFin 0 program = pure Fin.elim0 := rfl

/-- Running `count + 1` repetitions executes `program` once and prepends its result to `count`
remaining repetitions. -/
theorem replicateFin_succ (count : ℕ) (program : OracleComp spec α) :
    replicateFin (count + 1) program =
      (program >>= fun first => Fin.cons first <$> replicateFin count program) := rfl

/-- Listing the coordinates gives exactly the existing repeated-run program. -/
@[simp] theorem map_ofFn_replicateFin (count : ℕ) (program : OracleComp spec α) :
    List.ofFn <$> replicateFin count program = replicate count program := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp [replicateFin_succ, replicate_succ, map_bind, Functor.map_map, List.ofFn_succ, ← ih]

/-- Listing the coordinates of a tuple of runs with one result type is traversing the indices in
order. -/
theorem map_ofFn_pi {m : ℕ} (programs : Fin m → OracleComp spec α) :
    List.ofFn <$> pi programs = (List.finRange m).mapM programs := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pi_succ, List.finRange_succ, List.mapM_cons, List.mapM_map, ← ih]
    simp [map_bind, Functor.map_map, List.ofFn_succ, Function.comp_def]

/-- A tuple is a possible result of `pi programs` exactly when each coordinate is a possible
result of its program. -/
theorem mem_supportWith_pi_iff (possible : (q : Query) → Set (spec q)) {m : ℕ}
    {β : Fin m → Type v} (programs : (i : Fin m) → OracleComp spec (β i)) (r : (i : Fin m) → β i) :
    r ∈ supportWith possible (pi programs) ↔ ∀ i, r i ∈ supportWith possible (programs i) := by
  induction m with
  | zero =>
    obtain rfl : r = fun i => i.elim0 := funext fun i => i.elim0
    simp
  | succ m ih =>
    simp only [pi_succ, mem_supportWith_bind_iff, mem_supportWith_map_iff, ih]
    refine ⟨fun ⟨first, h0, rest, hs, hEq⟩ => hEq ▸ Fin.cases h0 hs, fun hr => ?_⟩
    exact ⟨r 0, hr 0, fun j => r j.succ, fun j => hr j.succ, funext (Fin.cases rfl fun _ => rfl)⟩

/-- The output law of a tuple of oracle computations is the product of the coordinate laws. -/
theorem evalWith_pi_eq_piFin (oracle : (q : Query) → PMF (spec q)) :
    ∀ {m : ℕ} {β : Fin m → Type v} (programs : ∀ i, OracleComp spec (β i)),
      evalWith oracle (pi programs) = Probability.PMF.piFin (fun i => evalWith oracle (programs i))
  | 0, _, _ => rfl
  | m + 1, _, programs => by
    simp only [pi_succ, Probability.PMF.piFin, evalWith_bind, evalWith_map,
      evalWith_pi_eq_piFin oracle (fun i => programs i.succ)]

end OracleComp

namespace ProbComp

open Probability

variable {α : Type}

/-- A tuple is in the support of `pi programs` if and only if each coordinate is in the support of
its coordinate program. -/
theorem mem_support_pi_iff {m : ℕ} {α : Fin m → Type}
    (programs : (i : Fin m) → ProbComp (α i)) (r : (i : Fin m) → α i) :
    r ∈ (eval (OracleComp.pi programs)).support ↔ ∀ i, r i ∈ (eval (programs i)).support := by
  simp only [support_eval]
  exact OracleComp.mem_supportWith_pi_iff _ programs r

/-- Evaluating `pi programs` depends only on the distributions of the individual programs. -/
theorem eval_pi_congr {m : ℕ} {α : Fin m → Type}
    {p q : (i : Fin m) → ProbComp (α i)} (h : ∀ i, eval (p i) = eval (q i)) :
    eval (OracleComp.pi p) = eval (OracleComp.pi q) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [OracleComp.pi_succ, eval_bind, eval_map, h 0, ih (fun i => h i.succ)]

/-- Mapping each coordinate program commutes with `pi`. -/
theorem eval_pi_map {m : ℕ} {α β : Fin m → Type}
    (programs : (i : Fin m) → ProbComp (α i)) (f : (i : Fin m) → α i → β i) :
    eval (OracleComp.pi (fun i => f i <$> programs i)) =
      (eval (OracleComp.pi programs)).map (fun r i => f i (r i)) := by
  induction m with
  | zero =>
    simp only [OracleComp.pi_zero, eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ m ih =>
    simp only [OracleComp.pi_succ, ih, pmf_norm]
    exact congrArg _ (funext fun _ => congrArg (PMF.map · _)
      (funext fun _ => funext (Fin.cases rfl fun _ => rfl)))

/-- Evaluating `pi` on pure coordinate programs yields `PMF.pure`. -/
@[simp] theorem eval_pi_pure {m : ℕ} {α : Fin m → Type} (x : (i : Fin m) → α i) :
    eval (OracleComp.pi (fun i => (pure (x i) : ProbComp (α i)))) = PMF.pure x := by
  induction m with
  | zero =>
    simp only [OracleComp.pi_zero, eval_pure]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | succ m ih =>
    simp only [OracleComp.pi_succ, ih (fun i => x i.succ), pmf_norm]
    exact congrArg PMF.pure (funext fun i => Fin.cases rfl (fun _ => rfl) i)

/-- Coordinatewise monadic bind distributes over `eval (OracleComp.pi ...)`. -/
theorem eval_pi_bind {m : ℕ} {α β : Fin m → Type}
    (p : (i : Fin m) → ProbComp (α i)) (q : (i : Fin m) → α i → ProbComp (β i)) :
    eval (OracleComp.pi (fun i => p i >>= q i)) =
      (eval (OracleComp.pi p)).bind fun a =>
        eval (OracleComp.pi (fun i => q i (a i))) := by
  induction m with
  | zero =>
    simp only [OracleComp.pi_zero, pmf_norm]
  | succ m ih =>
    simp only [OracleComp.pi_succ, ih, pmf_norm]
    pmf_swap

/-- Pairing independent coordinate programs in `OracleComp.pi` is equivalent to binding two
independent `OracleComp.pi` runs. -/
theorem eval_pi_pair {m : ℕ} {α β : Fin m → Type}
    (p : (i : Fin m) → ProbComp (α i)) (q : (i : Fin m) → ProbComp (β i)) :
    eval (OracleComp.pi (fun i => do
      let a ← p i
      let b ← q i
      return (a, b))) =
      (eval (OracleComp.pi p)).bind fun a =>
        (eval (OracleComp.pi q)).map fun b i => (a i, b i) := by
  simp only [bind_pure_comp]
  rw [eval_pi_bind]
  refine congrArg (eval (OracleComp.pi p)).bind (funext fun a => ?_)
  exact eval_pi_map q (fun i b => (a i, b))

/-- Swapping `Fin m` and `Fin k` in a nested `OracleComp.pi` preserves the evaluated `PMF`. -/
theorem eval_pi_comm {m k : ℕ} {α : Fin m → Fin k → Type}
    (p : (i : Fin m) → (s : Fin k) → ProbComp (α i s)) :
    eval (OracleComp.pi (fun i => OracleComp.pi (fun s => p i s))) =
      (eval (OracleComp.pi (fun s => OracleComp.pi (fun i => p i s)))).map
        (fun f i s => f s i) := by
  induction k with
  | zero =>
    simp only [OracleComp.pi_zero, eval_pi_pure, eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (funext fun _ => funext fun s => s.elim0)
  | succ k ih =>
    simp only [OracleComp.pi_succ (m := k)]
    rw [eval_pi_bind]
    simp only [eval_pi_map, ih (fun i s => p i s.succ), pmf_norm]
    refine congrArg (eval (OracleComp.pi fun i => p i 0)).bind (funext fun first => ?_)
    refine congrArg (PMF.map · _) (funext fun rest => ?_)
    ext i s
    exact Fin.cases rfl (fun _ => rfl) s

/-- Replacing one coordinate `j` of `pi programs` by a fresh draw from `p'` evaluates to
`pi (Function.update programs j p')`. -/
theorem eval_bind_pi_update_of {m : ℕ} {α : Fin m → Type} (programs : (i : Fin m) → ProbComp (α i))
    (j : Fin m) (p' : ProbComp (α j)) :
    (eval p').bind (fun t => (eval (OracleComp.pi programs)).map fun r =>
      Function.update r j t) = eval (OracleComp.pi (Function.update programs j p')) := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [OracleComp.pi_succ, Function.update_self, pmf_norm, Fin.update_cons_zero,
        PMF.bind_const]
      refine congrArg (eval p').bind (funext fun t => congrArg (PMF.map (Fin.cons t)) ?_)
      exact eval_pi_congr fun i => by rw [Function.update_of_ne (Fin.succ_ne_zero i)]
    | succ k =>
      simp only [OracleComp.pi_succ, Function.update_of_ne (Fin.succ_ne_zero k).symm, pmf_norm,
        ← Fin.cons_update]
      pmf_swap with x
      have hupd : (fun i : Fin m => Function.update programs k.succ p' i.succ) =
          Function.update (fun i : Fin m => programs i.succ) k p' :=
        funext fun i => by
          rcases eq_or_ne i k with rfl | hne
          · simp
          · simp [hne, Fin.succ_inj]
      rw [hupd, ← ih (fun i => programs i.succ) k p']
      simp only [pmf_norm]

/-- Resampling one coordinate of `pi programs` from its own program leaves the law unchanged. -/
theorem eval_bind_pi_update {m : ℕ} {α : Fin m → Type} (programs : (i : Fin m) → ProbComp (α i))
    (j : Fin m) :
    (eval (programs j)).bind (fun t => (eval (OracleComp.pi programs)).map fun r =>
      Function.update r j t) = eval (OracleComp.pi programs) := by
  simpa only [Function.update_eq_self] using eval_bind_pi_update_of programs j (programs j)

/-- Evaluating a tuple of closed programs produces the product of their coordinate laws. -/
theorem eval_pi_eq_piFin {m : ℕ} {β : Fin m → Type} (programs : ∀ i, ProbComp (β i)) :
    eval (OracleComp.pi programs) = Probability.PMF.piFin fun i => eval (programs i) :=
  OracleComp.evalWith_pi_eq_piFin unifOracle programs

/-- Mapping `List.ofFn` over `eval (OracleComp.pi programs)` has the same law as
`eval ((List.finRange m).mapM programs)`. -/
theorem eval_pi_map_ofFn {m : ℕ} (programs : Fin m → ProbComp α) :
    (eval (OracleComp.pi programs)).map List.ofFn =
      eval ((List.finRange m).mapM programs) := by
  rw [← eval_map, OracleComp.map_ofFn_pi]

/-- When each coordinate type is finite, `eval (pi programs)` is the independent product
distribution `PMF.pi`. -/
theorem eval_pi {m : ℕ} {α : Fin m → Type} [∀ i, Finite (α i)]
    (programs : (i : Fin m) → ProbComp (α i)) :
    eval (OracleComp.pi programs) = PMF.pi (fun i => eval (programs i)) := by
  induction m with
  | zero =>
    ext r
    obtain rfl : r = fun i => i.elim0 := funext fun i => i.elim0
    simp
  | succ m ih =>
    rw [OracleComp.pi_succ, eval_bind]
    ext r
    simp only [eval_map, ih, PMF.bind_apply, PMF.map_apply, PMF.pi_apply]
    rw [Fin.prod_univ_succ, tsum_eq_single (r 0)]
    · congr 1
      rw [tsum_eq_single (fun i : Fin m => r i.succ)]
      · exact ite_eq_left (funext (Fin.cases rfl fun _ => rfl))
      · exact fun b hb => ite_eq_right fun hEq =>
          hb (funext fun i => by simpa using (congrFun hEq i.succ).symm)
    · intro a ha
      refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun b => ite_eq_right fun hEq => ?_)
      exact ha (by simpa using (congrFun hEq 0).symm)

/-- Independent uniform coordinates give the uniform distribution on tuples: `eval` of the
coordinatewise uniform programs is `PMF.uniformOfFintype` on the product. -/
theorem eval_pi_uniform {m : ℕ} {α : Fin m → Type} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] :
    eval (OracleComp.pi fun i => uniform (α i)) = PMF.uniformOfFintype ((i : Fin m) → α i) := by
  simp only [eval_pi, eval_uniform, Probability.PMF.pi_uniformOfFintype]

/-- Binding `eval (pi programs)` to a continuation that depends only on `I.restrict r` is
equivalent to running only the programs in `I` via `piRestrict`. No finiteness assumption on `α`
is needed. -/
theorem eval_bind_restrict_pi {m : ℕ} {α : Fin m → Type} {β : Type}
    (I : Finset (Fin m)) (programs : (i : Fin m) → ProbComp (α i))
    (k : ((i : I) → α i.val) → PMF β) :
    (eval (OracleComp.pi programs)).bind (fun r => k (I.restrict r)) =
      (eval (OracleComp.piRestrict I (I.restrict programs))).bind k := by
  induction m with
  | zero =>
    simp only [OracleComp.pi_zero, OracleComp.piRestrict, eval_pure, PMF.pure_bind]
    exact congrArg k (funext fun i => i.val.elim0)
  | succ m ih =>
    let I' : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.succ ∈ I)
    have htail (z : (0 : Fin (m + 1)) ∈ I → α 0) (first : α 0)
        (hz : ∀ h0 : (0 : Fin (m + 1)) ∈ I, first = z h0) :
        (eval (OracleComp.pi fun i : Fin m => programs i.succ)).bind
            (fun x => k (I.restrict (Fin.cons first x))) =
          (eval (OracleComp.piRestrict (α := fun j => α j.succ) I'
            (fun j => programs j.val.succ))).bind fun rest =>
            k fun i => Fin.cases (motive := fun idx => idx ∈ I → α idx) z
              (fun j hj => rest ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
              i.val i.property := by
      refine (congrArg (eval _).bind (funext fun rest => ?_)).trans
        (ih (α := fun j => α j.succ) I' (fun j => programs j.succ) _)
      exact congrArg k (funext fun ⟨i, hi⟩ =>
        Fin.cases (motive := fun idx => ∀ h : idx ∈ I, Fin.cons first rest idx =
          Fin.cases (motive := fun idx => idx ∈ I → α idx) z
            (fun j hj => I'.restrict rest ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
            idx h) hz (fun _ _ => rfl) i hi)
    simp only [OracleComp.pi_succ, OracleComp.piRestrict, pmf_norm]
    by_cases h0 : (0 : Fin (m + 1)) ∈ I
    · simp only [dite_eq_left h0, pmf_norm]
      exact congrArg _ (funext fun first => htail (fun _ => first) first fun _ => rfl)
    · simp only [dite_eq_right h0, pmf_norm]
      rw [congrArg (eval (programs 0)).bind
        (funext fun first => htail (fun hk => (h0 hk).elim) first fun hk => (h0 hk).elim),
        PMF.bind_const]
      rfl

/-- Restricting `eval (pi programs)` to a subset `I : Finset (Fin m)` has the same law as
`piRestrict I (I.restrict programs)`. -/
theorem eval_map_restrict_pi {m : ℕ} {α : Fin m → Type}
    (I : Finset (Fin m)) (programs : (i : Fin m) → ProbComp (α i)) :
    (eval (OracleComp.pi programs)).map I.restrict =
      eval (OracleComp.piRestrict I (I.restrict programs)) := by
  simpa only [PMF.map, Function.comp_def, PMF.bind_pure] using
    eval_bind_restrict_pi I programs PMF.pure

/-- The vector support consists exactly of the tuples of individually supported values. -/
theorem mem_support_replicateFin_iff (count : ℕ) (program : ProbComp α)
    (values : Fin count → α) :
    values ∈ (eval (OracleComp.replicateFin count program)).support ↔
      ∀ i, values i ∈ (eval program).support :=
  mem_support_pi_iff (fun _ : Fin count => program) values

/-- Finite coordinate distributions give the independent product law. -/
theorem eval_replicateFin [Finite α] (count : ℕ) (program : ProbComp α) :
    eval (OracleComp.replicateFin count program) =
      Probability.PMF.pi (fun _ : Fin count => eval program) :=
  eval_pi (fun _ : Fin count => program)

/-- Repeating a representation of each sampled value gives the represented vector law. -/
theorem eval_replicateFin_map {β : Type} {source : ProbComp α} {encoded : ProbComp β}
    {encode : α → β} (h : eval encoded = (eval source).map encode) (count : ℕ) :
    eval (OracleComp.replicate count encoded) =
      (eval (OracleComp.replicateFin count source)).map
        (fun values => List.ofFn (fun i => encode (values i))) := by
  rw [eval_replicate_map h, ← OracleComp.map_ofFn_replicateFin, eval_map, PMF.map_comp]
  simp only [Function.comp_def, List.map_ofFn]

/-- Mapping each coordinate after independent runs agrees with mapping each run's outcome.
Neither outcome type needs to be finite. -/
theorem eval_replicateFin_map_coords {β : Type} (count : ℕ) (program : ProbComp α)
    (f : α → β) :
    eval (OracleComp.replicateFin count (f <$> program)) =
      (eval (OracleComp.replicateFin count program)).map (fun values i => f (values i)) :=
  eval_pi_map (fun _ : Fin count => program) (fun _ => f)

/-- Disjoint blocks of one uniform tape realize a vector of independently sampled values.
The output type may be infinite, and either the count or the block width may be zero. -/
theorem eval_replicateFin_of_uniformList (count width : ℕ) (program : ProbComp α)
    (evaluate : List Bool → α)
    (hlaw : eval program = (BitString.uniformList width).map evaluate) :
    eval (OracleComp.replicateFin count program) =
      (BitString.uniformList (count * width)).map (fun tape i =>
        evaluate (List.ofFn (BitString.block (BitString.ofList (count * width) tape) i))) := by
  apply PMF.map_injective List.ofFn_injective
  rw [← eval_map, OracleComp.map_ofFn_replicateFin,
    eval_replicate_of_uniformList count width program evaluate hlaw, PMF.map_comp]
  simp only [Function.comp_def, BitString.listRows_eq_ofFn, List.map_ofFn]

end ProbComp

end Cslib
