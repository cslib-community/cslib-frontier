/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation

/-!
# Hashed-Output Salted Key-Homomorphic PRF: Definitions and `T = 0` Bound

Models the hashed-output variant `saltedKhPrfHashed H a k x = H (a, x, some (k * H (a, x, none)))`
over a single random oracle `H : Salt x X x Option G -> G`, together with its adaptive experiments,
`AI-ROM` games, query-count bounds, slice-decomposition and `patchH2` involution helpers, and
unconditional `T = 0` bound `P / |Salt|`.

Because the secret key `k` is never exposed unhashed (not even as `k * g`), `saltedKhPrfHashed` is
information-theoretically (unconditionally) secure in both the `(P, T)`-`BF-ROM` and the
`(S, T)`-`AI-ROM`. The general `(P, T)`-`BF-ROM` unconditional bound is in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound`.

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
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.patchH2`: oracle assembly and `H2` patching involution.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedRealExperiment`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_saltedKhPrfHashedIdealExperiment`: query
  bounds.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_zero_le`: unconditional `(P, 0)`-
  `BF-ROM` bound `P / |Salt|`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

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
      (saltedKhPrfHashedRealLoop a k B rem st).IsQueryBounded ((rem + 1) * T + 2 * rem) := by
  simpa [Nat.mul_comm _ 2] using Internal.isQueryBounded_bind_natLoop
    (saltedKhPrfHashedRealLoop a k B) (fun st => B (a, st)) T 2 (fun st => hB (a, st))
    (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
    (fun r st ih => ⟨_, rfl, fun resp => by
      cases resp with
      | guess _ => exact .pure _ _
      | eval x st' =>
        have h1 : 1 + (1 + ((r + 1) * T + r * 2)) = 2 + ((r + 1) * T + r * 2) := by omega
        rw [← h1]
        exact (IsQueryBounded.query (a, x, none)).bind fun h₁ =>
          (IsQueryBounded.query (a, x, some (k • h₁))).bind fun y => ih (some (st', y))⟩)

/-- Query bound for `saltedKhPrfHashedTableLoop`: `(rem + 1) * T` queries. -/
public theorem Internal.isQueryBounded_hashedTableLoop {Salt X G State : Type} {T : ℕ}
    (a : Salt) (f : X → G) {B : SaltedKhPrfHashedOnline Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × G)),
      (saltedKhPrfHashedTableLoop a f B rem st).IsQueryBounded ((rem + 1) * T) := by
  simpa using Internal.isQueryBounded_bind_natLoop (saltedKhPrfHashedTableLoop a f B)
    (fun st => B (a, st)) T 0 (fun st => hB (a, st))
    (fun st => ⟨_, rfl, fun resp => by cases resp <;> exact .pure _ 0⟩)
    (fun r st ih => ⟨_, rfl, fun resp => by
      cases resp with
      | guess _ => exact .pure _ _
      | eval x st' => simpa using ih (some (st', f x))⟩)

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
      Internal.isQueryBounded_hashedTableLoop a f hB m none).mono (by omega)

/-! ### Oracle Assembly and Internal Slice Helpers -/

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

namespace Internal

/-- Per-salt slice of the real hashed-output `BF-ROM` experiment. -/
@[expose] public noncomputable def hashedRealSliceAt {q : ℕ} {Salt X G State : Type} [NeZero q]
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    [DecidableEq G] [SMul (ZMod q) G] {P : ℕ}
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    (m : ℕ) (B : SaltedKhPrfHashedOnline Salt X G State) (a : Salt) : Game :=
  O.toPMF.bind fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
    ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))

/-- Per-salt slice of the ideal hashed-output `BF-ROM` experiment. -/
@[expose] public noncomputable def hashedIdealSliceAt {Salt X G State : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    [DecidableEq G] {P : ℕ} (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    (m : ℕ) (B : SaltedKhPrfHashedOnline Salt X G State) (a : Salt) : Game :=
  O.toPMF.bind fun H => (uniformOracle X G).bind fun f =>
    ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p))

/-- Decompose a bit-fixing oracle at an unfixed salt `a` into `(H0, h1, h2)`. -/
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

/-- Rewrite the real hashed-output loop as the table-driven loop at `x |-> h2 (x, k * h1 x)`. -/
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

/-- Involution resampling `(h2, fun x => h2 (x, k * h1 x))` into `(patchH2 k h1 h2 f, f)`. -/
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

/-- Decomposes the real and ideal hashed-output `BF-ROM` games over the sampled salt. -/
public theorem bfrom_hashed_decomp {q : ℕ} {Salt X G State : Type} [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G]
    [Nonempty G] [DecidableEq G] [SMul (ZMod q) G] {P : ℕ}
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P) (m : ℕ)
    (B : SaltedKhPrfHashedOnline Salt X G State) :
    bfromGame O (saltedKhPrfHashedRealExperiment (q := q) m) B =
      (PMF.uniformOfFintype Salt).bind (hashedRealSliceAt (q := q) O m B) ∧
    bfromGame O (saltedKhPrfHashedIdealExperiment m) B =
      (PMF.uniformOfFintype Salt).bind (hashedIdealSliceAt O m B) :=
  ⟨bfromGame_sample2_comm O (fun a k => saltedKhPrfHashedRealLoop a k B m none),
    bfromGame_sample2_comm O (fun a f => saltedKhPrfHashedTableLoop a f B m none)⟩

end Internal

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
  have hok (a : Salt) (ha : a ∉ bad) :
      Internal.hashedRealSliceAt (q := q) O m B a = Internal.hashedIdealSliceAt O m B a := by
    change O.toPMF.bind (fun H => (PMF.uniformOfFintype (ZMod q)).bind fun k =>
        ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run fun p => pure (H p))) =
      O.toPMF.bind (fun H => (uniformOracle X G).bind fun f =>
        ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H p)))
    conv_lhs => rw [Internal.hashed_slice_decomp O ha _]
    conv_rhs => rw [Internal.hashed_slice_decomp O ha _]
    refine congrArg (PMF.bind _) (funext fun H0 => ?_)
    have hinner (k : ZMod q) (h₁ : X → G) :
        ((uniformOracle (X × G) G).bind fun h₂ =>
          ProbComp.eval ((saltedKhPrfHashedRealLoop a k B m none).run
            fun p => pure (mkHashedOracle a H0 h₁ h₂ p))) =
        (uniformOracle X G).bind fun f =>
          ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run fun p => pure (H0 p)) := by
      simp_rw [Internal.hashedRealLoop_eq_patched, eval_hashedTableLoop_zero_eq a _ H0 _ hB]
      simpa only [PMF.bind_const] using Internal.uniform_patchH2_eq k h₁ fun _ f =>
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
  obtain ⟨hrEq, hiEq⟩ := Internal.bfrom_hashed_decomp (q := q) O m B
  rw [hrEq, hiEq]
  simpa only [mul_zero, Finset.sum_const_zero, add_zero] using
    Internal.bfrom_salt_avg_le O (Internal.hashedRealSliceAt O m B)
      (Internal.hashedIdealSliceAt O m B) (fun _ => 0) (fun _ => le_rfl) fun a ha => by
        simp [hok a ha]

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
