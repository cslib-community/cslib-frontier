/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Linking
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction

/-!
# Machines that intertwine up to a substitution of their imports

Two machines, possibly with different imports and exports, intertwine up to a state map `φ` and a
substitution `τ` of the second machine's imports when each activation of the first, run from
`φ s`, is the activation of the second, run from `s`, with its calls replaced by `τ`. This
generalizes `Machine.runFrom_map_state`, which keeps the imports. The lemmas here lift such an
intertwining from activations to runs, links and compositions.

## Main results

* `Cslib.ProbOracleComp.simulate_query_self`: substituting every call by itself changes nothing.
* `Cslib.Crypto.Protocols.UC.Machine.runFrom_simulate`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_simulate_left`,
  `Cslib.Crypto.Protocols.UC.Machine.runFrom_simulate_self`: from activations to runs.
* `Cslib.Crypto.Protocols.UC.Machine.link_simulate`: from activations to links.
* `Cslib.Crypto.Protocols.UC.Machine.comp_runFrom_simulate`,
  `Cslib.Crypto.Protocols.UC.Machine.comp_handle_simulate`: intertwining compositions.
* `Cslib.Crypto.Protocols.UC.Machine.comp_init_map`,
  `Cslib.Crypto.Protocols.UC.Machine.comp_init_pure`: initial states of compositions.
* `Cslib.Crypto.Protocols.UC.Machine.link_of_init_map`,
  `Cslib.Crypto.Protocols.UC.Machine.link_of_init_pure`: linking against a machine whose initial
  state is known.
-/

public section

namespace Cslib.ProbOracleComp

variable {ιE : Type} {E : ιE → Type} {α : Type}

/-- Substituting every call by itself changes nothing. -/
theorem simulate_query_self (p : ProbOracleComp E α) :
    simulate (fun q => query (spec := E) q) p = p := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih => simp only [simulate_bind, simulate_sample, ih]
  | query_bind q cont ih => simp only [simulate_bind, simulate_query, ih]

end Cslib.ProbOracleComp

namespace Cslib.Crypto.Protocols.UC.Machine

variable {ιO ιE ιE₁ ιE₂ ιI₁ ιI₂ : Type} {O : ιO → Type} {E : ιE → Type} {E₁ : ιE₁ → Type}
  {E₂ : ιE₂ → Type} {I₁ : ιI₁ → Type} {I₂ : ιI₂ → Type} {α : Type}

/-- If translating each call of `O` and running it against `M₁` is running its translation against
`M₂` and then substituting `τ` for `M₂`'s imports, up to the state map `φ`, the same holds for
every program over `O`. -/
theorem runFrom_simulate (M₁ : Machine I₁ E₁) (M₂ : Machine I₂ E₂) (φ : M₂.State → M₁.State)
    (σ₁ : (q : ιO) → ProbOracleComp E₁ (O q)) (σ₂ : (q : ιO) → ProbOracleComp E₂ (O q))
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, M₁.runFrom (σ₁ q) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom (σ₂ q) s))
    (Y : ProbOracleComp O α) (s : M₂.State) :
    M₁.runFrom (ProbOracleComp.simulate σ₁ Y) (φ s) =
      Prod.map _root_.id φ <$>
        ProbOracleComp.simulate τ (M₂.runFrom (ProbOracleComp.simulate σ₂ Y) s) := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, runFrom_bind,
      runFrom_sample, bind_map_left, map_bind, ih]
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, runFrom_bind, h,
      bind_map_left, map_bind, ih, Prod.map_fst, Prod.map_snd, id_eq]

/-- `runFrom_simulate` for programs over `M₂`'s own exports. -/
theorem runFrom_simulate_left (M₁ : Machine I₁ E₁) (M₂ : Machine I₂ E₂) (φ : M₂.State → M₁.State)
    (σ : (q : ιE₂) → ProbOracleComp E₁ (E₂ q)) (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, M₁.runFrom (σ q) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Y : ProbOracleComp E₂ α) (s : M₂.State) :
    M₁.runFrom (ProbOracleComp.simulate σ Y) (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom Y s) := by
  have := runFrom_simulate M₁ M₂ φ σ (fun q => ProbOracleComp.query q) τ
    (fun q s => by rw [runFrom_query]; exact h q s) Y s
  rwa [ProbOracleComp.simulate_query_self] at this

/-- `runFrom_simulate` for two machines with the same exports. -/
theorem runFrom_simulate_self (M₁ : Machine I₁ E) (M₂ : Machine I₂ E) (φ : M₂.State → M₁.State)
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (h : ∀ q s, (M₁.handle q).run (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Y : ProbOracleComp E α) (s : M₂.State) :
    M₁.runFrom Y (φ s) = Prod.map _root_.id φ <$> ProbOracleComp.simulate τ (M₂.runFrom Y s) := by
  have := runFrom_simulate_left M₁ M₂ φ (fun q => ProbOracleComp.query q) τ
    (fun q s => by rw [runFrom_query]; exact h q s) Y s
  rwa [ProbOracleComp.simulate_query_self] at this

/-- Linking intertwines like running, when the initial states correspond. -/
theorem link_simulate (M₁ : Machine I₁ E) (M₂ : Machine I₂ E) (φ : M₂.State → M₁.State)
    (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i)) (hinit : M₁.init = φ <$> M₂.init)
    (h : ∀ q s, (M₁.handle q).run (φ s) =
      Prod.map _root_.id φ <$> ProbOracleComp.simulate τ ((M₂.handle q).run s))
    (Z : ProbOracleComp E α) :
    M₁.link Z = ProbOracleComp.simulate τ (M₂.link Z) := by
  simp only [link, hinit, ProbOracleComp.sample_map, bind_map_left,
    runFrom_simulate_self M₁ M₂ φ τ h, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map, Functor.map_map]
  rfl

/-- Intertwining the outer machines activation by activation, and the inner machines run by run,
intertwines the compositions. -/
theorem comp_runFrom_simulate {ιJ₁ ιJ₂ : Type} {J₁ : ιJ₁ → Type} {J₂ : ιJ₂ → Type}
    (A₁ : Machine J₁ E₁) (A₂ : Machine J₂ E₂) (P₁ : Machine I₁ J₁) (P₂ : Machine I₂ J₂)
    (ψ : A₂.State → A₁.State) (χ : P₂.State → P₁.State)
    (σE : (q : ιE₂) → ProbOracleComp E₁ (E₂ q))
    (σ : (j : ιJ₂) → ProbOracleComp J₁ (J₂ j)) (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (hA : ∀ q s, A₁.runFrom (σE q) (ψ s) =
      Prod.map _root_.id ψ <$> ProbOracleComp.simulate σ ((A₂.handle q).run s))
    (hP : ∀ {β : Type} (Y : ProbOracleComp J₂ β) s,
      P₁.runFrom (ProbOracleComp.simulate σ Y) (χ s) =
        Prod.map _root_.id χ <$> ProbOracleComp.simulate τ (P₂.runFrom Y s))
    (q : ιE₂) (s : A₂.State × P₂.State) :
    (A₁.comp P₁).runFrom (σE q) (Prod.map ψ χ s) =
      Prod.map _root_.id (Prod.map ψ χ) <$>
        ProbOracleComp.simulate τ (((A₂.comp P₂).handle q).run s) := by
  rcases s with ⟨sA, sP⟩
  refine (runFrom_comp A₁ P₁ (σE q) (ψ sA) (χ sP)).trans ?_
  change _ = Prod.map _root_.id (Prod.map ψ χ) <$>
    ProbOracleComp.simulate τ (Equiv.prodAssoc _ _ _ <$> P₂.runFrom ((A₂.handle q).run sA) sP)
  rw [hA, runFrom_map, hP, ProbOracleComp.simulate_map, Functor.map_map, Functor.map_map,
    Functor.map_map]
  rfl

/-- `comp_runFrom_simulate` for compositions with the same exports, activation by activation. -/
theorem comp_handle_simulate {ιJ₁ ιJ₂ : Type} {J₁ : ιJ₁ → Type} {J₂ : ιJ₂ → Type}
    (A₁ : Machine J₁ E) (A₂ : Machine J₂ E) (P₁ : Machine I₁ J₁) (P₂ : Machine I₂ J₂)
    (ψ : A₂.State → A₁.State) (χ : P₂.State → P₁.State)
    (σ : (j : ιJ₂) → ProbOracleComp J₁ (J₂ j)) (τ : (i : ιI₂) → ProbOracleComp I₁ (I₂ i))
    (hA : ∀ q s, (A₁.handle q).run (ψ s) =
      Prod.map _root_.id ψ <$> ProbOracleComp.simulate σ ((A₂.handle q).run s))
    (hP : ∀ {β : Type} (Y : ProbOracleComp J₂ β) s,
      P₁.runFrom (ProbOracleComp.simulate σ Y) (χ s) =
        Prod.map _root_.id χ <$> ProbOracleComp.simulate τ (P₂.runFrom Y s))
    (q : ιE) (s : A₂.State × P₂.State) :
    ((A₁.comp P₁).handle q).run (Prod.map ψ χ s) =
      Prod.map _root_.id (Prod.map ψ χ) <$>
        ProbOracleComp.simulate τ (((A₂.comp P₂).handle q).run s) := by
  refine (runFrom_query (A₁.comp P₁) q _).symm.trans ?_
  exact comp_runFrom_simulate A₁ A₂ P₁ P₂ ψ χ (fun q => ProbOracleComp.query q) σ τ
    (fun q s => (runFrom_query A₁ q (ψ s)).trans (hA q s)) hP q s

/-- Initialization of compositions related by state maps. -/
theorem comp_init_map {ιJ₁ ιJ₂ : Type} {J₁ : ιJ₁ → Type} {J₂ : ιJ₂ → Type}
    (A₁ : Machine J₁ E₁) (A₂ : Machine J₂ E₂) (P₁ : Machine I₁ J₁) (P₂ : Machine I₂ J₂)
    (ψ : A₂.State → A₁.State) (χ : P₂.State → P₁.State)
    (hA : A₁.init = ψ <$> A₂.init) (hP : P₁.init = χ <$> P₂.init) :
    (A₁.comp P₁).init = Prod.map ψ χ <$> (A₂.comp P₂).init := by
  rw [comp_init, comp_init, hA, hP]
  simp only [map_bind, bind_map_left, map_pure, Prod.map_apply]
  rfl

/-- Linking against a machine whose initial state is a function of a sample runs the program from
that function of the sample. -/
theorem link_of_init_map {β : Type} (M : Machine I₁ E) (X : ProbComp β) (g : β → M.State)
    (h : M.init = g <$> X) (Z : ProbOracleComp E α) :
    M.link Z = ProbOracleComp.sample X >>= fun x => Prod.fst <$> M.runFrom Z (g x) := by
  unfold link
  rw [h, ProbOracleComp.sample_map, bind_map_left]

/-- Linking against a machine whose initial state is fixed runs the program from it. -/
theorem link_of_init_pure (M : Machine I₁ E) (s : M.State) (h : M.init = pure s)
    (Z : ProbOracleComp E α) : M.link Z = Prod.fst <$> M.runFrom Z s := by
  unfold link
  rw [h, ProbOracleComp.sample_pure, pure_bind]

/-- A composition with an inner machine whose initial state is fixed. -/
theorem comp_init_pure {ιJ : Type} {J : ιJ → Type} (A : Machine J E) (P : Machine I₁ J)
    (u : P.State) (h : P.init = pure u) :
    (A.comp P).init = (fun sA => (sA, u)) <$> A.init := by
  rw [comp_init, h, pure_bind, bind_pure_comp]

end Cslib.Crypto.Protocols.UC.Machine
