/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Hashed-Output Salted Key-Homomorphic PRF: Definitions, CDH Game, and `T = 0` Bound

Models the hashed-output variant `saltedKhPrfHashed H a k x = H (a, x, some (k * H (a, x, none)))`
over a single random oracle `H : Salt x X x Option G -> G`, together with its adaptive experiments,
`AI-ROM` games, query-count bounds, trapdoor-free single-target CDH game (`saltedKhPrfCDHGame`
using `simulateState logHandler`), and unconditional `T = 0` bound `P / |Salt|`.

The `(P, T)`-`BF-ROM` `CDH`-to-`PRF` reduction is in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound`.

**Scope disclosure (intermediate reduction step, issue `#25914`):** `saltedKhPrfCDHGame` embeds
the proof-built query-extraction simulator without an adversary efficiency class or reduction
efficiency certificate (tracked in `#25914`). For `T >= 1`, bounding it directly requires
`P < |G|`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfHashedDomain`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfHashed`: domain and construction.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfHashedOnline`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.SaltedKhPrfHashedAdversary`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfHashedRealLoop`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfHashedTableLoop`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfHashedRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfHashedIdealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfHashedRealGame`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfHashedIdealGame`: interface, experiments, and
  games.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.mkHashedOracle`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.saltedKhPrfCDHGame`: oracle assembly and trapdoor-free CDH
  game.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedIdealExperiment`: query
  bounds.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_zero_le`: unconditional `(P, 0)`-
  `BF-ROM` bound `P / |Salt|`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.OracleComp Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Construction, Experiments, and Query Bounds -/

/-- Single random-oracle domain splitting `H1(a, x) := H (a, x, none)` and
`H2(a, x, y) := H (a, x, some y)`. -/
public abbrev SaltedKhPrfHashedDomain (Salt X G : Type) : Type :=
  Salt × X × Option G

/-- Hashed-output salted key-homomorphic PRF: `H2(a, x, k * H1(a, x))`. -/
@[expose] public def saltedKhPrfHashed {q : ℕ} {Salt X G : Type} [SMul (ZMod q) G]
    (H : SaltedKhPrfHashedDomain Salt X G → G) (a : Salt) (k : ZMod q) (x : X) : G :=
  H (a, x, some (k • H (a, x, none)))

/-- Online callback type for the hashed-output adaptive PRF game. -/
public abbrev SaltedKhPrfHashedOnline (Salt X G State : Type) : Type :=
  SaltedKhPrfInput Salt G State →
    ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) (SaltedKhPrfAction X State)

/-- `(S, T)`-`AI-ROM` adversary type for the hashed-output adaptive PRF game. -/
public abbrev SaltedKhPrfHashedAdversary (Salt X G State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedKhPrfHashedDomain Salt X G) G S
    (SaltedKhPrfInput Salt G State) (SaltedKhPrfAction X State)

/-- Real adaptive `rem`-evaluation-query loop for `saltedKhPrfHashed`. -/
@[expose] public def saltedKhPrfHashedRealLoop {q : ℕ} {Salt X G State : Type} [SMul (ZMod q) G]
    (a : Salt) (k : ZMod q) (B : SaltedKhPrfHashedOnline Salt X G State) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool
  | 0, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval _ _ => pure false
  | rem' + 1, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval x st' => do
      let h₁ ← ProbOracleComp.query (a, x, none)
      let y ← ProbOracleComp.query (a, x, some (k • h₁))
      saltedKhPrfHashedRealLoop a k B rem' (some (st', y))

/-- Table-driven adaptive `rem`-evaluation-query loop answering `eval x` with `f x`. -/
@[expose] public def saltedKhPrfHashedTableLoop {Salt X G State : Type}
    (a : Salt) (f : X → G) (B : SaltedKhPrfHashedOnline Salt X G State) :
    ℕ → Option (State × G) → ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool
  | 0, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval _ _ => pure false
  | rem' + 1, st => do
    match ← B (a, st) with
    | .guess b => pure b
    | .eval x st' => saltedKhPrfHashedTableLoop a f B rem' (some (st', f x))

section HashedExperiments

variable {q : ℕ} {Salt X G State : Type}
  [NeZero q] [Fintype Salt] [Nonempty Salt] [Nonempty G]

/-- Real adaptive `m`-evaluation-query experiment for `saltedKhPrfHashed`. -/
@[expose] public noncomputable def saltedKhPrfHashedRealExperiment [SMul (ZMod q) G]
    (m : ℕ) (B : SaltedKhPrfHashedOnline Salt X G State) :
    ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedKhPrfHashedRealLoop a k B m none

/-- Ideal adaptive `m`-evaluation-query experiment for `saltedKhPrfHashed`. -/
@[expose] public noncomputable def saltedKhPrfHashedIdealExperiment [Fintype X] [DecidableEq X]
    [Fintype G] (m : ℕ) (B : SaltedKhPrfHashedOnline Salt X G State) :
    ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let f ← ProbOracleComp.sample ($ᵗ (X → G))
  saltedKhPrfHashedTableLoop a f B m none

/-- Real `AI-ROM` game for `saltedKhPrfHashed`. -/
@[expose] public noncomputable def saltedKhPrfHashedRealGame
    [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    [SMul (ZMod q) G] {S : ℕ} (m : ℕ) (A : SaltedKhPrfHashedAdversary Salt X G State S) : Game :=
  airomGame (saltedKhPrfHashedRealExperiment (q := q) m) A

/-- Ideal `AI-ROM` game for `saltedKhPrfHashed`. -/
@[expose] public noncomputable def saltedKhPrfHashedIdealGame
    [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    {S : ℕ} (m : ℕ) (A : SaltedKhPrfHashedAdversary Salt X G State S) : Game :=
  airomGame (saltedKhPrfHashedIdealExperiment m) A

end HashedExperiments

private theorem isQueryBounded_hashedRealLoop {q : ℕ} {Salt X G State : Type} [SMul (ZMod q) G]
    {T : ℕ} (a : Salt) (k : ZMod q) {B : SaltedKhPrfHashedOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfHashedRealLoop a k B rem st).IsQueryBounded ((rem + 1) * T + 2 * rem)
  | 0, st => by
    unfold saltedKhPrfHashedRealLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | rem' + 1, st => by
    unfold saltedKhPrfHashedRealLoop
    have hsum : T + (1 + (1 + ((rem' + 1) * T + 2 * rem'))) =
        (rem' + 2) * T + 2 * (rem' + 1) := by ring
    refine ((hB (a, st)).bind (m := 1 + (1 + ((rem' + 1) * T + 2 * rem'))) fun resp => ?_).mono
      hsum.le
    cases resp with
    | guess b => exact .pure b _
    | eval x st' =>
      exact (IsQueryBounded.query (a, x, none)).bind fun h₁ =>
        (IsQueryBounded.query (a, x, some (k • h₁))).bind fun y =>
          isQueryBounded_hashedRealLoop a k hB rem' (some (st', y))

public theorem isQueryBounded_hashedTableLoop {Salt X G State : Type} {T : ℕ}
    (a : Salt) (f : X → G) {B : SaltedKhPrfHashedOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfHashedTableLoop a f B rem st).IsQueryBounded ((rem + 1) * T)
  | 0, st => by
    unfold saltedKhPrfHashedTableLoop
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | rem' + 1, st => by
    unfold saltedKhPrfHashedTableLoop
    have hsum : T + (rem' + 1) * T = (rem' + 2) * T := by ring
    refine ((hB (a, st)).bind (m := (rem' + 1) * T) fun resp => ?_).mono hsum.le
    cases resp with
    | guess b => exact .pure b _
    | eval x st' => exact isQueryBounded_hashedTableLoop a f hB rem' (some (st', f x))

/-- Query bound for `saltedKhPrfHashedRealExperiment`: `(m + 1) * T + 2 * m` queries. -/
public theorem isQueryBounded_saltedKhPrfHashedRealExperiment {q : ℕ} {Salt X G State : Type}
    [NeZero q] [Fintype Salt] [Nonempty Salt]
    [SMul (ZMod q) G] {m T : ℕ} {B : SaltedKhPrfHashedOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfHashedRealExperiment (q := q) m B).IsQueryBounded ((m + 1) * T + 2 * m) := by
  unfold saltedKhPrfHashedRealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun k =>
      isQueryBounded_hashedRealLoop a k hB m none).mono (by omega)

/-- Query bound for `saltedKhPrfHashedIdealExperiment`: `(m + 1) * T` queries. -/
public theorem isQueryBounded_saltedKhPrfHashedIdealExperiment {Salt X G State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {m T : ℕ} {B : SaltedKhPrfHashedOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedKhPrfHashedIdealExperiment m B).IsQueryBounded ((m + 1) * T) := by
  unfold saltedKhPrfHashedIdealExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (X → G))).bind fun f =>
      isQueryBounded_hashedTableLoop a f hB m none).mono (by omega)

/-! ### Oracle Assembly and Trapdoor-Free Single-Target CDH Game -/

/-- Assemble a hashed-PRF random oracle from base oracle `H0` outside salt `a`, `h1 : X -> G` on
`none`, and `h2 : X x G -> G` on `some`. -/
@[expose] public def mkHashedOracle {Salt X G : Type} [DecidableEq Salt]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₁ : X → G) (h₂ : X × G → G) :
    SaltedKhPrfHashedDomain Salt X G → G
  | (a', x, none) => if a' = a then h₁ x else H0 (a', x, none)
  | (a', x, some y) => if a' = a then h₂ (x, y) else H0 (a', x, some y)

/-- Replace `h2 (x, k * h1 x)` with `f x` (involution on `(h2, f)`). -/
@[expose] public def patchH2 {q : ℕ} {X G : Type} [DecidableEq G] [SMul (ZMod q) G]
    (k : ZMod q) (h₁ : X → G) (h₂ : X × G → G) (f : X → G) : X × G → G :=
  fun (x, y) => if y = k • h₁ x then f x else h₂ (x, y)

/-- Trapdoor-free single-target CDH extraction game for `saltedKhPrfHashed`: plants
`H1(a, x) := r x * (beta * g)` (using only `beta * g`, never `alpha` or `beta`), logs queries via
`simulateState logHandler`, picks a uniformly random query index `idx : Fin ((m + 1) * T)`, and
accepts iff that query is `(a, x, some w)` with `r x != 0` and `(r x)^-1 * w = (alpha * beta) * g`.
Returns `PMF.pure false` when `(m + 1) * T = 0`. -/
@[expose] public noncomputable def saltedKhPrfCDHGame {q : ℕ} {Salt X G State : Type}
    [NeZero q] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    {P : ℕ} (g : G) (m T : ℕ) (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    (B : SaltedKhPrfHashedOnline Salt X G State) : Game :=
  if hQ : 0 < (m + 1) * T then
    haveI : Nonempty (Fin ((m + 1) * T)) := ⟨⟨0, hQ⟩⟩
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          O.toPMF.bind fun H0 =>
            (uniformOracle (X × G) G).bind fun h₂ =>
              (uniformOracle X (ZMod q)).bind fun r =>
                (uniformOracle X G).bind fun f =>
                  (PMF.uniformOfFintype (Fin ((m + 1) * T))).bind fun idx =>
                    ProbComp.eval do
                      let (_, log) ← (simulateState logHandler
                        (saltedKhPrfHashedTableLoop a f B m none)).run []
                        |>.run fun p => pure (mkHashedOracle a H0 (fun x => r x • (β • g)) h₂ p)
                      return match log[idx.val]? with
                        | some ((a', x, some w), _) =>
                          decide (a' = a ∧ r x ≠ 0 ∧ (r x)⁻¹ • w = (α * β) • g)
                        | _ => false
  else PMF.pure false

/-- When `T = 0`, `saltedKhPrfCDHGame` returns `PMF.pure false`. -/
@[simp] public theorem saltedKhPrfCDHGame_zero_queries {q : ℕ} {Salt X G State : Type}
    [NeZero q] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    {P : ℕ} (g : G) (m : ℕ) (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    (B : SaltedKhPrfHashedOnline Salt X G State) :
    saltedKhPrfCDHGame (q := q) g m 0 O B = PMF.pure false := by
  simp [saltedKhPrfCDHGame]

/-! ### Shared Slice-Decomposition and Patch Helpers -/

public theorem hashed_slice_decomp {Salt X G : Type}
    [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    {P : ℕ} (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P) {a : Salt}
    (ha : a ∉ O.fixed.image Prod.fst)
    (F : (SaltedKhPrfHashedDomain Salt X G → G) → PMF Bool) :
    O.toPMF.bind F = O.toPMF.bind fun H0 => (uniformOracle X G).bind fun h₁ =>
      (uniformOracle (X × G) G).bind fun h₂ => F (mkHashedOracle a H0 h₁ h₂) := by
  let e : X ⊕ (X × G) → SaltedKhPrfHashedDomain Salt X G
    | .inl x => (a, x, none)
    | .inr (x, y) => (a, x, some y)
  have he : Function.Injective e := by
    rintro (x₁ | ⟨x₁, y₁⟩) (x₂ | ⟨x₂, y₂⟩) h
    · simp only [e, Prod.mk.injEq, and_true, true_and] at h
      exact congrArg Sum.inl h
    · simp only [e, Prod.mk.injEq, reduceCtorEq, and_false] at h
    · simp only [e, Prod.mk.injEq, reduceCtorEq, and_false] at h
    · simp only [e, Prod.mk.injEq, Option.some.injEq, true_and] at h
      exact congrArg Sum.inr (Prod.ext h.1 h.2)
  have hfree : ∀ u, e u ∉ O.fixed := by
    rintro (x | ⟨x, y⟩) hm
    · exact ha (Finset.mem_image.mpr ⟨(a, x, none), hm, rfl⟩)
    · exact ha (Finset.mem_image.mpr ⟨(a, x, some y), hm, rfl⟩)
  have hExt (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₁ : X → G) (h₂ : X × G → G) :
      Function.extend e (Sum.elim h₁ h₂) H0 = mkHashedOracle a H0 h₁ h₂ := by
    funext ⟨a', x, opt⟩
    by_cases h' : a' = a
    · subst h'
      cases opt with
      | none => simpa [e, mkHashedOracle] using he.extend_apply (Sum.elim h₁ h₂) H0 (.inl x)
      | some y => simpa [e, mkHashedOracle] using he.extend_apply (Sum.elim h₁ h₂) H0 (.inr (x, y))
    · rw [Function.extend_apply']
      · cases opt <;> simp [mkHashedOracle, h']
      · rintro ⟨x₁ | ⟨x₁, y₁⟩, hx⟩
        · simp only [e, Prod.mk.injEq] at hx
          exact h' hx.1.symm
        · simp only [e, Prod.mk.injEq] at hx
          exact h' hx.1.symm
  refine (O.toPMF_bind_bind_extend he hfree F).symm.trans
    (congrArg (PMF.bind _) (funext fun H0 => ?_))
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv
    (Equiv.sumArrowEquivProdArrow X (X × G) G).symm, PMF.bind_map,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun h₁ => congrArg (PMF.bind _) (funext fun h₂ =>
    congrArg F (hExt H0 h₁ h₂)))

public theorem hashedRealLoop_eq_patched {q : ℕ} {Salt X G State : Type}
    [DecidableEq Salt] [SMul (ZMod q) G]
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (k : ZMod q)
    (h₁ : X → G) (h₂ : X × G → G) (B : SaltedKhPrfHashedOnline Salt X G State) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      ProbComp.eval ((saltedKhPrfHashedRealLoop a k B rem st).run
        fun p => pure (mkHashedOracle a H0 h₁ h₂ p)) =
      ProbComp.eval ((saltedKhPrfHashedTableLoop a (fun x => h₂ (x, k • h₁ x)) B rem st).run
        fun p => pure (mkHashedOracle a H0 h₁ h₂ p))
  | 0, _ => rfl
  | rem' + 1, st => by
    rw [saltedKhPrfHashedRealLoop, saltedKhPrfHashedTableLoop, run_bind, run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval x st' =>
      simp only [run_bind, run_query, pure_bind, mkHashedOracle, ↓reduceIte]
      exact hashedRealLoop_eq_patched a H0 k h₁ h₂ B rem' (some (st', h₂ (x, k • h₁ x)))

public theorem uniform_patchH2_eq {q : ℕ} {X G : Type} [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] [DecidableEq G] [SMul (ZMod q) G] (k : ZMod q) (h₁ : X → G)
    (F : (X × G → G) → (X → G) → PMF Bool) :
    ((uniformOracle (X × G) G).bind fun h₂ => F h₂ (fun x => h₂ (x, k • h₁ x))) =
    ((uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f =>
      F (patchH2 k h₁ h₂ f) f) := by
  let e : (X × G → G) × (X → G) ≃ (X × G → G) × (X → G) :=
    { toFun := fun p => (patchH2 k h₁ p.1 p.2, fun x => p.1 (x, k • h₁ x))
      invFun := fun p => (patchH2 k h₁ p.1 p.2, fun x => p.1 (x, k • h₁ x))
      left_inv := fun ⟨h₂, f⟩ => Prod.ext
        (funext fun ⟨x, y⟩ => by by_cases h : y = k • h₁ x <;> simp [patchH2, h])
        (funext fun x => by simp [patchH2])
      right_inv := fun ⟨h₂, f⟩ => Prod.ext
        (funext fun ⟨x, y⟩ => by by_cases h : y = k • h₁ x <;> simp [patchH2, h])
        (funext fun x => by simp [patchH2]) }
  have hconst : (uniformOracle (X × G) G).bind (fun h₂ => F h₂ (fun x => h₂ (x, k • h₁ x))) =
      (uniformOracle (X × G) G).bind (fun h₂ =>
        (uniformOracle X G).bind fun _ => F h₂ (fun x => h₂ (x, k • h₁ x))) :=
    congrArg (PMF.bind _) (funext fun _ => (PMF.bind_const _ _).symm)
  have hprod (Gfn : (X × G → G) × (X → G) → PMF Bool) :
      ((uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f => Gfn (h₂, f)) =
      (PMF.uniformOfFintype ((X × G → G) × (X → G))).bind Gfn := by
    rw [uniformOracle, uniformOracle, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def]
  calc _ = (uniformOracle (X × G) G).bind (fun h₂ =>
            (uniformOracle X G).bind fun _ => F h₂ (fun x => h₂ (x, k • h₁ x))) := hconst
    _ = (PMF.uniformOfFintype ((X × G → G) × (X → G))).bind
          (fun p => F p.1 (fun x => p.1 (x, k • h₁ x))) :=
        hprod (fun p => F p.1 (fun x => p.1 (x, k • h₁ x)))
    _ = (PMF.uniformOfFintype ((X × G → G) × (X → G))).bind
          (fun p => F (patchH2 k h₁ p.1 p.2) p.2) := by
        conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun ⟨h₂, f⟩ => ?_)
        simp only [Function.comp_def, e, Equiv.coe_fn_mk]
        have hf : (fun x => patchH2 k h₁ h₂ f (x, k • h₁ x)) = f :=
          funext fun x => by simp [patchH2]
        rw [hf]
    _ = _ := (hprod _).symm

private theorem eval_hashedTableLoop_zero_eq {Salt X G State : Type}
    (a : Salt) (H H' : SaltedKhPrfHashedDomain Salt X G → G) (f : X → G)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∀ rem st,
      ProbComp.eval ((saltedKhPrfHashedTableLoop a f B rem st).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfHashedTableLoop a f B rem st).run fun p => pure (H' p))
  | 0, st => by
    simp only [saltedKhPrfHashedTableLoop, run_bind, ProbComp.eval_bind,
      eval_run_eq_of_isQueryBounded_zero (hB (a, st)) H H']
    exact congrArg (PMF.bind _) (funext fun r => by cases r <;> simp [run_pure])
  | rem' + 1, st => by
    simp only [saltedKhPrfHashedTableLoop, run_bind, ProbComp.eval_bind,
      eval_run_eq_of_isQueryBounded_zero (hB (a, st)) H H']
    exact congrArg (PMF.bind _) (funext fun r => by
      cases r with
      | guess _ => rfl
      | eval x st' => exact eval_hashedTableLoop_zero_eq a H H' f hB rem' (some (st', f x)))

/-- Unconditional zero-RO-query (`T = 0`) `BF-ROM` bound for `saltedKhPrfHashed`: `P / |Salt|`. -/
public theorem bfrom_saltedKhPrfHashed_zero_le {q : ℕ} {Salt X G State : Type} [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [DecidableEq G]
    [SMul (ZMod q) G] {P m : ℕ}
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedKhPrfHashedRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfHashedIdealExperiment m) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  let bad : Finset Salt := O.fixed.image Prod.fst
  let rA (a : Salt) : Game := O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
    ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))
  let iA (a : Salt) : Game := O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
    ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))
  have hrEq : bfromGame O (saltedKhPrfHashedRealExperiment (q := q) m) B =
      (PMF.uniformOfFintype Salt).bind rA := by
    simpa only [bfromGame, evalAgainstOracle, saltedKhPrfHashedRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform, rA] using
      Internal.bfromGame_sample_comm O (fun a =>
        ProbOracleComp.sample ($ᵗ ZMod q) >>= fun k => saltedKhPrfHashedRealLoop a k B m none)
  have hiEq : bfromGame O (saltedKhPrfHashedIdealExperiment m) B =
      (PMF.uniformOfFintype Salt).bind iA := by
    simpa only [bfromGame, evalAgainstOracle, saltedKhPrfHashedIdealExperiment, run_bind,
      run_sample, ProbComp.eval_bind, ProbComp.eval_uniform, iA, uniformOracle] using
      Internal.bfromGame_sample_comm O (fun a =>
        ProbOracleComp.sample ($ᵗ (X → G)) >>= fun f => saltedKhPrfHashedTableLoop a f B m none)
  have hok (a : Salt) (ha : a ∉ bad) : rA a = iA a := by
    change O.toPMF.bind (fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))) =
      O.toPMF.bind (fun H => (uniformOracle X G).bind fun f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p)))
    conv_lhs => rw [hashed_slice_decomp O ha _]
    conv_rhs => rw [hashed_slice_decomp O ha _]
    refine congrArg (PMF.bind _) (funext fun H0 => ?_)
    have hinner (k : ZMod q) (h₁ : X → G) :
        ((uniformOracle (X × G) G).bind fun h₂ =>
          ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run
            fun p => pure (mkHashedOracle a H0 h₁ h₂ p))) =
        (uniformOracle X G).bind fun f =>
          ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H0 p)) := by
      simp_rw [hashedRealLoop_eq_patched, eval_hashedTableLoop_zero_eq a _ H0 _ hB]
      simpa only [PMF.bind_const] using uniform_patchH2_eq k h₁ fun _ f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H0 p))
    have hR' : ((uniformOracle X G).bind fun h₁ => (uniformOracle (X × G) G).bind fun h₂ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun k =>
          ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run
            fun p => pure (mkHashedOracle a H0 h₁ h₂ p))) =
      (uniformOracle X G).bind fun f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H0 p)) := by
      refine (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)).trans ?_
      simp_rw [hinner, PMF.bind_const]
    refine hR'.trans (Eq.symm ?_)
    refine (congrArg (PMF.bind (uniformOracle X G)) (funext fun h₁ =>
      congrArg (PMF.bind (uniformOracle (X × G) G)) (funext fun h₂ =>
        congrArg (PMF.bind (uniformOracle X G)) (funext fun f =>
          eval_hashedTableLoop_zero_eq a (mkHashedOracle a H0 h₁ h₂) H0 f hB m none)))).trans ?_
    simp only [PMF.bind_const]
  have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  rw [hrEq, hiEq]
  have hbd := NNReal.coe_le_coe.mpr <| Game.advantage_bind_le_succProbability_bind_on_support
    (PMF.uniformOfFintype Salt) rA iA (fun a => PMF.pure (if a ∈ bad then true else false))
    fun a _ => by
      by_cases ha : a ∈ bad
      · simpa [ha, Game.succProbability] using Game.advantage_le_one (rA a) (iA a)
      · simp [ha, hok a ha]
  rw [Internal.bad_salt_prob_eq bad] at hbd
  exact hbd.trans (by gcongr)

/-! ### Closed Hashed Experiment Non-Vacuity Witnesses -/

private example :
    let B : SaltedKhPrfHashedOnline Unit Bool (ZMod 17) Unit := fun _ => pure (.guess true)
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfHashedRealExperiment (q := 17) 1 B).run fun _ => pure 0)) = 1 ∧
    Game.succProbability (ProbComp.eval
      ((saltedKhPrfHashedIdealExperiment 1 B).run fun _ => pure 0)) = 1 := by
  intro B
  simp only [saltedKhPrfHashedRealExperiment, saltedKhPrfHashedIdealExperiment,
    saltedKhPrfHashedRealLoop, saltedKhPrfHashedTableLoop, B, run_bind, run_sample, run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const, Game.succProbability,
    PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one, and_self]

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
