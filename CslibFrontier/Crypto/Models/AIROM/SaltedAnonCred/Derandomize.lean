/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Probability.IID.Fintype

/-!
# Coin-Pre-Sampling Derandomization and Coupling for `ProbOracleComp`

Converts any `ProbOracleComp (fun _ : Q => R) alpha` over a finite response type `R` into a
`ProbComp (OracleComp (fun _ : Q => R) alpha)` that pre-draws all internal randomness into a
deterministic oracle decision tree (`derandomize`, `derandomizeCont`), together with a coupled
product variant (`derandomizePairCont`) used by `SaltedAnonCred.Reduction` to couple the real
and simulated issuance loops without requiring `[Fintype State]`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.sampleFin`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.sampleFintype`: independent `ProbComp` tuple samplers.
* `Cslib.Crypto.AIROM.SaltedAnonCred.derandomizeCont`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.derandomize`: pre-sample internal coins into a deterministic
  `OracleComp`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.derandomizePairCont`: coupled derandomization producing a
  pair of deterministic `OracleComp`s sharing the same internal coins on `p`.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.derandomizeCont_bind`: monadic bind law.
* `Cslib.Crypto.AIROM.SaltedAnonCred.eval_run_eq_eval_derandomize`: exact semantic preservation
  against every deterministic oracle `h : Q -> R`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_of_mem_support_derandomize`: query-bound
  preservation on the support.
* `Cslib.Crypto.AIROM.SaltedAnonCred.eval_derandomizePairCont_fst`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.eval_derandomizePairCont_snd`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.mem_support_derandomizePairCont_rel`: marginal laws and
  relational invariant preservation for `derandomizePairCont`.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

/-! ### Independent `ProbComp` Sampling over `Fintype` -/

/-- Sample independent `ProbComp` draws over `Fin n`. -/
@[expose] public noncomputable def sampleFin {α : Type} :
    ∀ {n : ℕ}, (Fin n → ProbComp α) → ProbComp (Fin n → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
    let a ← f 0
    let rest ← sampleFin (fun i => f i.succ)
    return Fin.cons a rest

/-- Sample independent `ProbComp` draws over a `Fintype` index `E`. -/
@[expose] public noncomputable def sampleFintype {E α : Type} [Fintype E]
    (f : E → ProbComp α) : ProbComp (E → α) :=
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  (fun v x => v (e.symm x)) <$> sampleFin (fun i => f (e i))

private theorem eval_sampleFin {α : Type} :
    ∀ {n : ℕ} (f : Fin n → ProbComp α),
      ProbComp.eval (sampleFin f) = Probability.PMF.piFin (fun i => ProbComp.eval (f i))
  | 0, _ => by
    ext v
    simp [sampleFin, Probability.PMF.piFin_apply, Subsingleton.elim v Fin.elim0]
  | _ + 1, f => by
    rw [sampleFin, ProbComp.eval_bind]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_sampleFin]
    rfl

private theorem eval_sampleFintype {E α : Type} [Fintype E] (f : E → ProbComp α) :
    ProbComp.eval (sampleFintype f) = Probability.PMF.piFintype (fun x => ProbComp.eval (f x)) := by
  simp only [sampleFintype, ProbComp.eval_map, eval_sampleFin, Probability.PMF.piFintype]

private theorem eval_sampleFin_pure {α : Type} :
    ∀ {n : ℕ} (g : Fin n → α), ProbComp.eval (sampleFin fun i => pure (g i)) = PMF.pure g
  | 0, g => by simp [sampleFin, Subsingleton.elim Fin.elim0 g]
  | _ + 1, g => by
    simp only [sampleFin, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      eval_sampleFin_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail g)

/-- Pre-sampling pure values over a `Fintype` produces the point mass on that function. -/
public theorem eval_sampleFintype_pure {E α : Type} [Fintype E] (g : E → α) :
    ProbComp.eval (sampleFintype fun x => pure (g x)) = ProbComp.eval (pure g) := by
  simp only [sampleFintype, ProbComp.eval_map, eval_sampleFin_pure, PMF.pure_map,
    ProbComp.eval_pure]
  congr 1
  funext x
  simp

private theorem piFintype_map_coord {E α β : Type} [Fintype E]
    (μ : E → PMF α) (g : E → α → β) :
    (Probability.PMF.piFintype μ).map (fun v x => g x (v x)) =
      Probability.PMF.piFintype (fun x => (μ x).map (g x)) := by
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  rw [Probability.PMF.piFintype_eq_map_piFin μ e,
    Probability.PMF.piFintype_eq_map_piFin (fun x => (μ x).map (g x)) e,
    Probability.PMF.piFin_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun v => funext fun x => ?_)
  simp

/-! ### Derandomization and Coupled Derandomization -/

/-- Convert `p : ProbOracleComp (fun _ : Q => R) alpha` followed by continuation `k` into a
`ProbComp` over deterministic `OracleComp` decision trees with all internal coins pre-drawn. -/
@[expose] public noncomputable def derandomizeCont {Q R α β : Type} [Fintype R]
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β)) :
    ProbComp (OracleComp (fun _ : Q => R) β) :=
  match p with
  | .pure a => k a
  | .liftBind (.inl n) cont => do
    let i ← ProbComp.unifFin n
    derandomizeCont (cont i) k
  | .liftBind (.inr q) cont =>
    (fun f => OracleComp.query (spec := fun _ : Q => R) q >>= f) <$>
      sampleFintype (fun r : R => derandomizeCont (cont r) k)

/-- Derandomize a `ProbOracleComp` into a `ProbComp` over deterministic `OracleComp`s. -/
@[expose] public noncomputable def derandomize {Q R α : Type} [Fintype R]
    (p : ProbOracleComp (fun _ : Q => R) α) : ProbComp (OracleComp (fun _ : Q => R) α) :=
  derandomizeCont p (fun a => pure (pure a))

/-- Coupled derandomization: runs `p` with shared internal coins and produces a pair of
deterministic `OracleComp`s determined by the coupled continuation `k`. -/
@[expose] public noncomputable def derandomizePairCont {Q R α β₁ β₂ : Type} [Fintype R]
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂)) :
    ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂) :=
  match p with
  | .pure a => k a
  | .liftBind (.inl n) cont => do
    let i ← ProbComp.unifFin n
    derandomizePairCont (cont i) k
  | .liftBind (.inr q) cont =>
    (fun f =>
      (OracleComp.query (spec := fun _ : Q => R) q >>= fun r => (f r).1,
       OracleComp.query (spec := fun _ : Q => R) q >>= fun r => (f r).2)) <$>
      sampleFintype (fun r : R => derandomizePairCont (cont r) k)

/-- `derandomizeCont` on `pure a` applies the continuation directly. -/
@[simp] public theorem derandomizeCont_pure {Q R α β : Type} [Fintype R]
    (a : α) (k : α → ProbComp (OracleComp (fun _ : Q => R) β)) :
    derandomizeCont (pure a : ProbOracleComp (fun _ : Q => R) α) k = k a := rfl

/-- `derandomize` on `pure a` returns `pure (pure a)`. -/
@[simp] public theorem derandomize_pure {Q R α : Type} [Fintype R] (a : α) :
    derandomize (pure a : ProbOracleComp (fun _ : Q => R) α) = pure (pure a) := rfl

private theorem derandomizeCont_sample_bind {Q R α β : Type} [Fintype R] (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β)) :
    derandomizeCont (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) k =
      (ProbComp.unifFin n >>= fun i => derandomizeCont (cont i) k) := rfl

private theorem derandomizeCont_query_bind {Q R α β : Type} [Fintype R] (q : Q)
    (cont : R → ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β)) :
    derandomizeCont (ProbOracleComp.query q >>= cont) k =
      ((fun f => OracleComp.query (spec := fun _ : Q => R) q >>= f) <$>
        sampleFintype (fun r : R => derandomizeCont (cont r) k)) := rfl

private theorem derandomizePairCont_sample_bind {Q R α β₁ β₂ : Type} [Fintype R] (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂)) :
    derandomizePairCont (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) k =
      (ProbComp.unifFin n >>= fun i => derandomizePairCont (cont i) k) := rfl

private theorem derandomizePairCont_query_bind {Q R α β₁ β₂ : Type} [Fintype R] (q : Q)
    (cont : R → ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂)) :
    derandomizePairCont (ProbOracleComp.query q >>= cont) k =
      ((fun f =>
          (OracleComp.query (spec := fun _ : Q => R) q >>= fun r => (f r).1,
           OracleComp.query (spec := fun _ : Q => R) q >>= fun r => (f r).2)) <$>
        sampleFintype (fun r : R => derandomizePairCont (cont r) k)) := rfl

/-- Monadic bind law for `derandomizeCont`. -/
public theorem derandomizeCont_bind {Q R α β γ : Type} [Fintype R]
    (p : ProbOracleComp (fun _ : Q => R) α)
    (f : α → ProbOracleComp (fun _ : Q => R) β)
    (k : β → ProbComp (OracleComp (fun _ : Q => R) γ)) :
    derandomizeCont (p >>= f) k = derandomizeCont p (fun a => derandomizeCont (f a) k) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    change (ProbComp.unifFin n >>= fun i => derandomizeCont (cont i >>= f) k) =
      (ProbComp.unifFin n >>= fun i => derandomizeCont (cont i) fun a => derandomizeCont (f a) k)
    exact congrArg (ProbComp.unifFin n >>= ·) (funext ih)
  | query_bind q cont ih =>
    change ((fun g => OracleComp.query (spec := fun _ : Q => R) q >>= g) <$>
        sampleFintype fun r => derandomizeCont (cont r >>= f) k) =
      ((fun g => OracleComp.query (spec := fun _ : Q => R) q >>= g) <$>
        sampleFintype fun r => derandomizeCont (cont r) fun a => derandomizeCont (f a) k)
    exact congrArg
      (fun h => (fun g => OracleComp.query (spec := fun _ : Q => R) q >>= g) <$> sampleFintype h)
      (funext ih)

/-! ### Semantic Preservation, Query Bounds, and Marginals -/

private theorem eval_run_bind_eq_eval_derandomizeCont {Q R α β : Type} [Fintype R]
    (h : Q → R) (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β)) :
    ProbComp.eval (p.run (fun q => pure (h q)) >>= fun a =>
        k a >>= fun det => OracleComp.interpret (fun q => (pure (h q) : ProbComp R)) det) =
      ProbComp.eval (derandomizeCont p k >>= fun det =>
        OracleComp.interpret (fun q => (pure (h q) : ProbComp R)) det) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    rw [derandomizeCont_sample_bind]
    change ProbComp.eval ((ProbComp.unifFin n >>= fun i =>
        (cont i).run fun q => pure (h q)) >>= fun a =>
        k a >>= fun det => OracleComp.interpret (fun q => (pure (h q) : ProbComp R)) det) =
      ProbComp.eval ((ProbComp.unifFin n >>= fun i => derandomizeCont (cont i) k) >>= fun det =>
        OracleComp.interpret (fun q => (pure (h q) : ProbComp R)) det)
    rw [bind_assoc, bind_assoc, ProbComp.eval_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind (ProbComp.eval (ProbComp.unifFin n))) (funext ih)
  | query_bind q cont ih =>
    rw [derandomizeCont_query_bind]
    change ProbComp.eval ((cont (h q)).run (fun q' => pure (h q')) >>= fun a =>
        k a >>= fun det => OracleComp.interpret (fun q' => (pure (h q') : ProbComp R)) det) = _
    rw [ih (h q)]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, eval_sampleFintype, PMF.bind_map,
      Function.comp_def, OracleComp.interpret_bind, OracleComp.interpret_query, pure_bind]
    have harg := congrArg (PMF.bind · (fun det =>
        ProbComp.eval (OracleComp.interpret (fun q' => (pure (h q') : ProbComp R)) det)))
      (Probability.PMF.piFintype_map_eval
        (fun r : R => ProbComp.eval (derandomizeCont (cont r) k)) (h q))
    simpa only [PMF.bind_map, Function.comp_def] using harg.symm

/-- **Exact Semantic Preservation of `derandomize`.** Running `p` against any deterministic oracle
`h : Q -> R` induces the exact same output distribution as sampling `det <- derandomize p` and
interpreting `det` against `h`. -/
public theorem eval_run_eq_eval_derandomize {Q R α : Type} [Fintype R]
    (h : Q → R) (p : ProbOracleComp (fun _ : Q => R) α) :
    ProbComp.eval (p.run (fun q => pure (h q))) =
      ProbComp.eval (derandomize p >>= fun det =>
        OracleComp.interpret (fun q => (pure (h q) : ProbComp R)) det) := by
  have heq := eval_run_bind_eq_eval_derandomizeCont h p (fun a => pure (pure a))
  simpa only [derandomize, pure_bind, OracleComp.interpret_pure, bind_pure] using heq

private theorem isQueryBounded_of_mem_support_derandomizeCont {Q R α β : Type} [Fintype R]
    {m : ℕ} {k : α → ProbComp (OracleComp (fun _ : Q => R) β)}
    (hk : ∀ a det, det ∈ (ProbComp.eval (k a)).support → det.IsQueryBounded m)
    (p : ProbOracleComp (fun _ : Q => R) α) :
    ∀ {n : ℕ}, p.IsQueryBounded n →
      ∀ det ∈ (ProbComp.eval (derandomizeCont p k)).support, det.IsQueryBounded (n + m) := by
  induction p using ProbOracleComp.induction with
  | pure a =>
    intro n _ det hdet
    exact (hk a det hdet).mono (Nat.le_add_left m n)
  | sample_bind k' cont ih =>
    intro n hp det hdet
    have hcont : ∀ i : Fin (k' + 1), (cont i).IsQueryBounded n :=
      (OracleComp.IsCostBounded.liftBind_iff.mp hp).2
    rw [derandomizeCont_sample_bind] at hdet
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hdet
    obtain ⟨i, _, hi⟩ := hdet
    exact ih i (hcont i) det hi
  | query_bind q cont ih =>
    intro n hp det hdet
    obtain ⟨hcost, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hp
    simp only [Sum.elim_inr] at hcost hcont
    rw [derandomizeCont_query_bind] at hdet
    simp only [ProbComp.eval_map, eval_sampleFintype, PMF.mem_support_map_iff] at hdet
    obtain ⟨f, hf, rfl⟩ := hdet
    rw [Probability.PMF.mem_support_piFintype_iff] at hf
    have hle : n - 1 + m + 1 ≤ n + m := by omega
    exact (OracleComp.IsCostBounded.liftBind (spec := fun _ : Q => R) (cost := fun _ => 1)
      q f (n - 1 + m) fun r => ih r (by simpa using hcont r) (f r) (hf r)).mono hle

/-- Every deterministic tree in the support of `derandomize p` respects `p`'s query bound. -/
public theorem isQueryBounded_of_mem_support_derandomize {Q R α : Type} [Fintype R] {n : ℕ}
    {p : ProbOracleComp (fun _ : Q => R) α} (hp : p.IsQueryBounded n)
    {det : OracleComp (fun _ : Q => R) α} (hdet : det ∈ (ProbComp.eval (derandomize p)).support) :
    det.IsQueryBounded n :=
  isQueryBounded_of_mem_support_derandomizeCont (m := 0)
    (fun _ _ hd => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hd
      subst hd
      exact .pure _ 0) p hp det hdet

private theorem eval_derandomizePairCont_map {Q R α β₁ β₂ γ : Type} [Fintype R]
    (proj : OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂ →
      OracleComp (fun _ : Q => R) γ)
    (hproj : ∀ (q : Q)
      (f : R → OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂),
      proj (OracleComp.query (spec := fun _ : Q => R) q >>= fun r => (f r).1,
        OracleComp.query (spec := fun _ : Q => R) q >>= fun r => (f r).2) =
      OracleComp.query (spec := fun _ : Q => R) q >>= fun r => proj (f r))
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂)) :
    ProbComp.eval (proj <$> derandomizePairCont p k) =
      ProbComp.eval (derandomizeCont p fun a => proj <$> k a) := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    rw [derandomizePairCont_sample_bind, derandomizeCont_sample_bind]
    simp only [ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
    exact congrArg (PMF.bind _) (funext fun i => by simpa [ProbComp.eval_map] using ih i)
  | query_bind q cont ih =>
    rw [derandomizePairCont_query_bind, derandomizeCont_query_bind]
    simp only [ProbComp.eval_map, eval_sampleFintype, PMF.map_comp, Function.comp_def, hproj]
    have harg : (fun f : R → OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂ =>
          OracleComp.query (spec := fun _ : Q => R) q >>= fun r => proj (f r)) =
        (fun g : R → OracleComp (fun _ : Q => R) γ =>
          OracleComp.query (spec := fun _ : Q => R) q >>= g) ∘ (fun f r => proj (f r)) := rfl
    rw [harg, ← PMF.map_comp, piFintype_map_coord]
    exact congrArg (PMF.map _) (congrArg Probability.PMF.piFintype
      (funext fun r => by simpa [ProbComp.eval_map] using ih r))

/-- First marginal of `derandomizePairCont` equals `derandomizeCont` with the first marginal of `k`.
-/
public theorem eval_derandomizePairCont_fst {Q R α β₁ β₂ : Type} [Fintype R]
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂)) :
    ProbComp.eval (Prod.fst <$> derandomizePairCont p k) =
      ProbComp.eval (derandomizeCont p fun a => Prod.fst <$> k a) :=
  eval_derandomizePairCont_map Prod.fst (fun _ _ => rfl) p k

/-- Second marginal of `derandomizePairCont` equals `derandomizeCont` with the second marginal of
`k`. -/
public theorem eval_derandomizePairCont_snd {Q R α β₁ β₂ : Type} [Fintype R]
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂)) :
    ProbComp.eval (Prod.snd <$> derandomizePairCont p k) =
      ProbComp.eval (derandomizeCont p fun a => Prod.snd <$> k a) :=
  eval_derandomizePairCont_map Prod.snd (fun _ _ => rfl) p k

/-- Relational invariant preservation for `derandomizePairCont`: any relation `Rel` closed under
simultaneous query branching (`liftBind`) and holding on `k` holds on the entire support of
`derandomizePairCont p k`. -/
public theorem mem_support_derandomizePairCont_rel {Q R α β₁ β₂ : Type} [Fintype R]
    (Rel : OracleComp (fun _ : Q => R) β₁ → OracleComp (fun _ : Q => R) β₂ → Prop)
    (hstep : ∀ (q : Q) (f₁ : R → OracleComp (fun _ : Q => R) β₁)
      (f₂ : R → OracleComp (fun _ : Q => R) β₂),
      (∀ r, Rel (f₁ r) (f₂ r)) →
      Rel (OracleComp.query (spec := fun _ : Q => R) q >>= f₁)
        (OracleComp.query (spec := fun _ : Q => R) q >>= f₂))
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β₁ × OracleComp (fun _ : Q => R) β₂))
    (hk : ∀ a d₁ d₂, (d₁, d₂) ∈ (ProbComp.eval (k a)).support → Rel d₁ d₂) :
    ∀ d₁ d₂, (d₁, d₂) ∈ (ProbComp.eval (derandomizePairCont p k)).support → Rel d₁ d₂ := by
  induction p using ProbOracleComp.induction with
  | pure a => exact hk a
  | sample_bind n cont ih =>
    intro d₁ d₂ hd
    rw [derandomizePairCont_sample_bind] at hd
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hd
    obtain ⟨i, _, hi⟩ := hd
    exact ih i d₁ d₂ hi
  | query_bind q cont ih =>
    intro d₁ d₂ hd
    rw [derandomizePairCont_query_bind] at hd
    simp only [ProbComp.eval_map, eval_sampleFintype, PMF.mem_support_map_iff] at hd
    obtain ⟨f, hf, heq⟩ := hd
    rw [Probability.PMF.mem_support_piFintype_iff] at hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hstep q (fun r => (f r).1) (fun r => (f r).2) fun r => ih r _ _ (hf r)

/-- Pointwise equality of continuations preserves the distribution of `derandomizeCont`. -/
public theorem eval_derandomizeCont_congr {Q R α β : Type} [Fintype R]
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k₁ k₂ : α → ProbComp (OracleComp (fun _ : Q => R) β))
    (hk : ∀ a, ProbComp.eval (k₁ a) = ProbComp.eval (k₂ a)) :
    ProbComp.eval (derandomizeCont p k₁) = ProbComp.eval (derandomizeCont p k₂) := by
  induction p using ProbOracleComp.induction with
  | pure a => exact hk a
  | sample_bind n cont ih =>
    rw [derandomizeCont_sample_bind, derandomizeCont_sample_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext ih)
  | query_bind q cont ih =>
    rw [derandomizeCont_query_bind, derandomizeCont_query_bind, ProbComp.eval_map,
      ProbComp.eval_map, eval_sampleFintype, eval_sampleFintype]
    exact congrArg (PMF.map _) (congrArg Probability.PMF.piFintype (funext ih))

/-- Unary invariant preservation for `derandomizeCont`: any predicate `Pred` closed under query
branching (`liftBind`) and holding on `k` holds on the entire support of `derandomizeCont p k`. -/
public theorem mem_support_derandomizeCont_pred {Q R α β : Type} [Fintype R]
    (Pred : OracleComp (fun _ : Q => R) β → Prop)
    (hstep : ∀ (q : Q) (f : R → OracleComp (fun _ : Q => R) β),
      (∀ r, Pred (f r)) → Pred (OracleComp.query (spec := fun _ : Q => R) q >>= f))
    (p : ProbOracleComp (fun _ : Q => R) α)
    (k : α → ProbComp (OracleComp (fun _ : Q => R) β))
    (hk : ∀ a d, d ∈ (ProbComp.eval (k a)).support → Pred d) :
    ∀ d, d ∈ (ProbComp.eval (derandomizeCont p k)).support → Pred d := by
  induction p using ProbOracleComp.induction with
  | pure a => exact hk a
  | sample_bind n cont ih =>
    intro d hd
    rw [derandomizeCont_sample_bind] at hd
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hd
    obtain ⟨i, _, hi⟩ := hd
    exact ih i d hi
  | query_bind q cont ih =>
    intro d hd
    rw [derandomizeCont_query_bind] at hd
    simp only [ProbComp.eval_map, eval_sampleFintype, PMF.mem_support_map_iff] at hd
    obtain ⟨f, hf, rfl⟩ := hd
    rw [Probability.PMF.mem_support_piFintype_iff] at hf
    exact hstep q f fun r => ih r (f r) (hf r)

end Cslib.Crypto.AIROM.SaltedAnonCred
