/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
public import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Activation
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Shared Concrete Pull-to-Push Bridge Helpers for `UCGlobalSetup`

Original library infrastructure (no cited theorem, no hardness assumption) providing external-query
preservation, sequential cost bounds, `ucTypedPushSystem`/`ucGTypedPushSystem` transfers,
adversary-free exact-fuel equivalences (`liftPartyOnly`, `liftPartyGlobal`, `noAdvEnvCost`), and
fuel-timeout sharpness helpers (`gAdvPartyProbeEnv`, `probe_fuel_sharpness_of_none`) shared across
`GlobalRO`, `ObservableRO`, and `ProgrammableRO` under `UC.Constructions.UCGlobalSetup`.

## Scope and model boundary

All transfers quantify strictly over embedded pull-model wrappers (`ucEnvComp`/`ucAdvComp`/
`ucProtoComp` and `ucGEnvComp`/`ucGAdvComp`/`ucGProtoComp`/`ucGSetupComp`), not arbitrary native
`PushComponent` or `EnvComponent` participants. No equivalence with interactive-Turing-machine UC
[Canetti2020] or generalized UC [CanettiDPW2007] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007], §2.2.2–§2.2.4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### External-query and total-call preservation -/

section QueryBounds

private theorem extQueryBounded_of_total {ι α : Type} {spec : ι → Type} {p : ProbOracleComp spec α}
    {t : ℕ} (h : OracleComp.IsQueryBounded p t) : ProbOracleComp.IsQueryBounded p t :=
  h.of_le fun q => by cases q <;> simp

/-- Cost bound for a single sequential oracle query under any weight function `w`. -/
theorem isCostBounded_seq_one {ι α : Type} {spec : ι → Type} {w : ℕ ⊕ ι → ℕ}
    (q : ι) (k : spec q → α) :
    OracleComp.IsCostBounded w (ProbOracleComp.query (spec := spec) q >>= fun r => pure (k r))
      (w (.inr q)) :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec spec) (Sum.inr q)).bind
    fun _ => .pure _ 0).mono (Nat.add_zero _).le

/-- Cost bound for two sequential oracle queries under any weight function `w`. -/
theorem isCostBounded_seq_two {ι α : Type} {spec : ι → Type} {w : ℕ ⊕ ι → ℕ} {c₂ : ℕ}
    (q₁ : ι) (q₂ : spec q₁ → ι) (k : ∀ r₁, spec (q₂ r₁) → α)
    (hc₂ : ∀ r₁, w (.inr (q₂ r₁)) ≤ c₂) :
    OracleComp.IsCostBounded w
      (ProbOracleComp.query (spec := spec) q₁ >>= fun r₁ =>
        ProbOracleComp.query (spec := spec) (q₂ r₁) >>= fun r₂ => pure (k r₁ r₂))
      (w (.inr q₁) + c₂) :=
  (OracleComp.IsCostBounded.query (spec := probOracleSpec spec) (Sum.inr q₁)).bind fun r₁ =>
    (isCostBounded_seq_one (q₂ r₁) (k r₁)).mono (hc₂ r₁)

/-- External-query lower bound `2 ≤ b` for two sequential external queries. -/
theorem two_le_of_isQueryBounded_seq_two {ι α : Type} {spec : ι → Type} {q₁ : ι}
    {q₂ : spec q₁ → ι} {k : ∀ r₁, spec (q₂ r₁) → α} {b : ℕ}
    (h : ProbOracleComp.IsQueryBounded
      (ProbOracleComp.query (spec := spec) q₁ >>= fun r₁ =>
        ProbOracleComp.query (spec := spec) (q₂ r₁) >>= fun r₂ => pure (k r₁ r₂)) b)
    (r₁ : spec q₁) : 2 ≤ b := by
  obtain ⟨h1, hk1⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
  obtain ⟨h2, _⟩ := OracleComp.IsCostBounded.liftBind_iff.mp (hk1 r₁)
  simp only [Sum.elim_inr] at h1 h2
  omega

/-- `UC.gDummyAdversary` makes at most `1` external query per activation. -/
theorem gDummyAdversary_isExtQueryBounded (n : ℕ) (NetQ NetR : Type) {ιG : Type}
    (GSpec : ιG → Type) (κ : ℕ) (C : Finset (Fin n)) :
    (UC.gDummyAdversary n NetQ NetR GSpec κ C).IsExtQueryBounded 1 := by
  have h := UC.gDummyAdversary_polyBounded n NetQ NetR GSpec κ C
  rw [Polynomial.eval_one] at h
  exact h.isExtQueryBounded

/-- Viewing any `IdealFunctionality` as a `GlobalProtocol` makes `0` external setup queries. -/
theorem toGlobalProtocol_isExtQueryBounded_zero {n : ℕ} {In Out BackQ BackR ιG : Type}
    {GSpec : ιG → Type} (F : UC.IdealFunctionality n In Out BackQ BackR)
    (κ : ℕ) (C : Finset (Fin n)) :
    (F.toGlobalProtocol (GSpec := GSpec) κ C).IsExtQueryBounded 0 := fun q _ => by
  rcases q with ⟨_, _⟩ | _ <;> exact ProbOracleComp.IsQueryBounded.sample _

private theorem extQueryBounded_rename {ι Q R α : Type} {L : ι → Type} {B : R → Type} (f : Q → R)
    {p : ProbOracleComp (L ⊕ₒ fun q => B (f q)) α} {k : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p k) :
    ProbOracleComp.IsQueryBounded (UC.GlobalPort.rename (B := B) L f p) k :=
  ProbOracleComp.IsQueryBounded.simulate (fun | .inl _ | .inr _ => .query _) hp

/-- Re-indexing a global protocol's setup port preserves `Machine.IsExtQueryBounded`. -/
theorem extQueryBounded_bindTarget {n : ℕ} {X Y U V Q R : Type} {B : R → Type} (f : Q → R)
    {π : UC.GlobalProtocol n X Y U V (fun q => B (f q))} {κ k : ℕ} {C : Finset (Fin n)}
    (h : (π κ C).IsExtQueryBounded k) :
    (UC.GlobalPort.bindTarget (B := B) f π κ C).IsExtQueryBounded k :=
  fun q s => ProbOracleComp.IsQueryBounded.simulate (fun _ => .query _) (h q s)

/-- Re-indexing a global adversary's setup port preserves `Machine.IsExtQueryBounded`. -/
theorem extQueryBounded_bindAdv {n : ℕ} {AQ AR BQ BR Q R : Type} {B : R → Type} (f : Q → R)
    {A : UC.GlobalAdversary n AQ AR BQ BR (fun q => B (f q))} {κ k : ℕ} {C : Finset (Fin n)}
    (h : (A κ C).IsExtQueryBounded k) :
    (UC.GlobalPort.bindAdv (B := B) f A κ C).IsExtQueryBounded k :=
  fun q s => extQueryBounded_rename f (h q s)

/-- Re-indexing a global environment's setup port preserves `ProbOracleComp.IsQueryBounded`. -/
theorem extQueryBounded_bindEnv {n : ℕ} {In Out AQ AR Q R : Type} {B : R → Type} (f : Q → R)
    {Z : UC.GlobalEnvironment n In Out AQ AR (fun q => B (f q))} {κ k : ℕ} {z : List Bool}
    (h : ProbOracleComp.IsQueryBounded (Z κ z) k) :
    ProbOracleComp.IsQueryBounded (UC.GlobalPort.bindEnv (B := B) f Z κ z) k :=
  extQueryBounded_rename f h

private theorem isExtQueryBounded_liftPartyWithG {n : ℕ} {In Out NetQ NetR ιG α : Type}
    {GSpec : ιG → Type} {p : ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) α} {t : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p t) :
    ProbOracleComp.IsQueryBounded (UC.liftPartyWithG (NetQ := NetQ) (NetR := NetR) p) t :=
  OracleComp.IsCostBounded.interpret (fun q => by
    rcases q with k | _ | _
    · exact OracleComp.IsCostBounded.query (spec := probOracleSpec
        (UC.protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (Sum.inl k)
    · exact ProbOracleComp.IsQueryBounded.query _
    · exact ProbOracleComp.IsQueryBounded.query _) hp

private theorem extQueryBounded_gCompose {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR ιG : Type}
    {GSpec : ιG → Type} {ρ : UC.GlobalHybridProtocol n In Out NetQ NetR SubIn SubOut GSpec}
    {σ : UC.GlobalProtocol n SubIn SubOut NQ NR GSpec} {κ tρ tσ : ℕ} {C : Finset (Fin n)}
    (hρ : (ρ κ C).IsExtQueryBounded tρ) (hσ : (σ κ C).IsExtQueryBounded tσ) :
    (UC.gCompose ρ σ κ C).IsExtQueryBounded (max tρ 1 * max tσ 1) := by
  have hwrap : (UC.gHybridWrap (NQ := UC.RoutedNetQ n SubIn NQ)
      (NR := UC.RoutedNetR SubOut NR) (ρ κ C)).IsExtQueryBounded (max tρ 1) := fun q s => by
    rcases q with p | oq | sq <;> dsimp only [UC.gHybridWrap, UC.hybridWrapWith]
    · exact (isExtQueryBounded_liftPartyWithG (hρ (.inl p) s)).mono (le_max_left _ _)
    · let s0 : (ρ κ C).State := s
      have hsub' : ProbOracleComp.IsQueryBounded
          ((Sum.inl (β := UC.RoutedNetR SubOut NR) <$> (ρ κ C).handle (.inr oq)).run s0) tρ := by
        rw [StateT.run_map]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hρ (.inr oq) s0)
      exact (isExtQueryBounded_liftPartyWithG hsub').mono (le_max_left _ _)
    · exact (OracleComp.isCostBounded_map_iff (f := fun a => (Sum.inr a, s)) _ _).mpr
        ((ProbOracleComp.IsQueryBounded.query _).mono (le_max_right _ _))
  refine hwrap.comp fun q s => ?_
  rcases q with q | g
  · exact (UC.isCostBounded_routeCorrupt C hσ q s).mono (le_max_left _ _)
  · exact (OracleComp.isCostBounded_map_iff (f := fun a => (a, s)) _ _).mpr
      ((ProbOracleComp.IsQueryBounded.query g).mono (le_max_right _ _))

/-- Exact external-query budget `max tρ 1 * max tσ 1` for authenticated `GlobalPort.compose ρ σ`
after binding to `D ∪ E`. -/
theorem extQueryBounded_globalPortCompose {n : ℕ} {I Q In Out NQ NR X Y U V : Type} {B : Q → Type}
    {D E : Set I} {ρ : UC.GlobalHybridProtocol n In Out NQ NR X Y (UC.GlobalPort.Inside E B)}
    {σ : UC.GlobalProtocol n X Y U V (UC.GlobalPort.Inside D B)} {κ tρ tσ : ℕ} {C : Finset (Fin n)}
    (hρ : (ρ κ C).IsExtQueryBounded tρ) (hσ : (σ κ C).IsExtQueryBounded tσ) :
    (UC.GlobalPort.bindTarget (B := UC.GlobalPort.Stamped I B) (UC.GlobalPort.inside (D ∪ E))
      (UC.GlobalPort.compose ρ σ) κ C).IsExtQueryBounded (max tρ 1 * max tσ 1) := by
  let R := UC.GlobalPort.Stamped I B
  have hbind : UC.GlobalPort.bindTarget (B := R) (UC.GlobalPort.inside (D ∪ E))
      (UC.GlobalPort.compose ρ σ) =
      UC.gCompose (UC.GlobalPort.bindOuter (B := R) (UC.GlobalPort.inside E) ρ)
        (UC.GlobalPort.bindTarget (B := R) (UC.GlobalPort.inside D) σ) :=
    (UC.GlobalPort.bindTarget_gCompose (B := R) (UC.GlobalPort.inside (D ∪ E)) _ _).trans <|
      congrArg₂ UC.gCompose
        (UC.GlobalPort.bindOuter_comp (D := R) (UC.GlobalPort.inside (D ∪ E))
          (Prod.map (Set.inclusion Set.subset_union_right) id) ρ)
        (UC.GlobalPort.bindTarget_comp (B := R) (UC.GlobalPort.inside (D ∪ E))
          (Prod.map (Set.inclusion Set.subset_union_left) id) σ)
  rw [hbind]
  exact extQueryBounded_gCompose (fun q s => extQueryBounded_rename _ (hρ q s))
    (extQueryBounded_bindTarget (B := R) (UC.GlobalPort.inside D) hσ)

/-- Closing a `HybridFunctionality` against a `0`-call-init local machine whose `runFrom` stays
within `1` total call on every input and backdoor yields a `1`-call-bounded protocol. -/
theorem isBounded_hybridClose {n : ℕ} {In Out BackQ BackR ι : Type} {I : ι → Type}
    (H : UC.HybridFunctionality n In Out BackQ BackR I)
    (R : ℕ → Finset (Fin n) → Machine OracleSpec.empty I) {κ : ℕ} {C : Finset (Fin n)} {sH sR}
    (hHinit : H.init κ C = pure sH) (hRinit : (R κ C).init = pure sR)
    (hIn : ∀ i x t s, OracleComp.IsQueryBounded ((R κ C).runFrom ((H.onInput i x).run t) s) 1)
    (hBack : ∀ q t s, OracleComp.IsQueryBounded ((R κ C).runFrom ((H.onBackdoor q).run t) s) 1) :
    (H.close R κ C).IsBounded 1 := by
  refine ⟨?_, fun q ⟨t, s⟩ => ?_⟩
  · simp only [UC.HybridFunctionality.close, UC.HybridFunctionality.toMachine, Machine.comp,
      hHinit, hRinit, pure_bind]
    exact .pure _ 1
  · rcases q with ⟨i, x⟩ | q
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hIn i x t s)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hBack q t s)

/-- Specialization of `isBounded_hybridClose` for stateless single-query fronts returning `some` of
a single oracle query with state preserved and no-op backdoors. -/
theorem isBounded_hybridClose_liftQuery {n : ℕ} {In Out : Type}
    (H : UC.HybridFunctionality n In Out Unit Unit (fun _ : In => Out))
    (R : ℕ → Finset (Fin n) → Machine OracleSpec.empty (fun _ : In => Out))
    {κ : ℕ} {C : Finset (Fin n)} {sH sR}
    (hHinit : H.init κ C = pure sH) (hRinit : (R κ C).init = pure sR)
    (hIn : ∀ i x t, (H.onInput i x).run t =
      (some <$> ProbOracleComp.query (spec := fun _ : In => Out) x) >>= fun v => pure (v, t))
    (hBack : ∀ u t, (H.onBackdoor u).run t = pure ((), t))
    (hR : ∀ x s, OracleComp.IsQueryBounded (((R κ C).handle x).run s) 1) :
    (H.close R κ C).IsBounded 1 :=
  isBounded_hybridClose H R hHinit hRinit (fun i x t s => by
    rw [hIn, bind_pure_comp, Machine.runFrom_map, Machine.runFrom_map, Machine.runFrom_query]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (hR x s)))
    (fun u t s => by
      rw [hBack, Machine.runFrom_pure]
      exact .pure _ 1)

end QueryBounds

/-! ### Concrete `ucTypedPushSystem` / `ucGTypedPushSystem` transfers -/

section ConcreteTransfers

open UC.GlobalPort

/-- Concrete `Game` adapter for the four-role embedded system `ucGTypedPushSystem G π A`. -/
@[expose] noncomputable def ucGTypedPushGame {m : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec)
    (π : UC.GlobalProtocol m In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary m In Out NetQ NetR AdvQ AdvR GSpec)
    (fuel : ℕ → List Bool → ℕ) (test : UC.GlobalTest m In Out AdvQ AdvR GSpec) (κ : ℕ) : Game :=
  typedPushGame (ucGTypedPushSystem G π A test.corrupted test.env κ) test.aux (fuel κ test.aux)

/-- Transfer `UC.ucGame` `IndistinguishableWithin` into `ucTypedPushGame` for a shared adversary
`A` and separate fuel schedules `fuel₁`, `fuel₂`. -/
theorem typedPush_sameAdv_indistinguishableWithin {n : ℕ} {In Out NQ NR AdvQ AdvR : Type}
    {π φ : UC.Protocol n In Out NQ NR} (A : UC.ExecAdversary n In Out NQ NR AdvQ AdvR)
    {Resource : Type*} {Within : ℕ → Resource → UCTest n In Out AdvQ AdvR → Prop}
    {ε : ℕ → Resource → ℝ≥0} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hEm : Game.IndistinguishableWithin (ucGame π A) (ucGame φ A) Within ε)
    (hsuff : ∀ κ r t, Within κ r t → ∃ bZ tA,
      ProbOracleComp.IsQueryBounded (t.env κ t.aux) bZ ∧
        (A κ t.corrupted).IsExtQueryBounded tA ∧
        ucPullBridgeFuel bZ tA ≤ fuel₁ κ t.aux ∧ ucPullBridgeFuel bZ tA ≤ fuel₂ κ t.aux) :
    Game.IndistinguishableWithin (ucTypedPushGame π A fuel₁) (ucTypedPushGame φ A fuel₂)
      Within ε :=
  ucTypedPushGame_indistinguishableWithin hEm
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, hf₁, _⟩ => ⟨b, a, hZ, hA, hf₁⟩)
    (fun κ r t hw => match hsuff κ r t hw with | ⟨b, a, hZ, hA, _, hf₂⟩ => ⟨b, a, hZ, hA, hf₂⟩)

/-- Lift `UC.Computational.Close` between plain-UC pull executions into `ucTypedPushSystem` with
separate real and ideal fuel schedules `fuel₁`, `fuel₂`. -/
theorem typedPush_close_two_fuel {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NQ₁ NR₁} {φ : UC.Protocol n In Out NQ₂ NR₂}
    {A : UC.ExecAdversary n In Out NQ₁ NR₁ AdvQ AdvR}
    {S : UC.ExecAdversary n In Out NQ₂ NR₂ AdvQ AdvR} {C : Finset (Fin n)}
    {Z : UC.Environment n In Out AdvQ AdvR}
    (hclose : UC.Computational.Close (UC.exec π A C Z) (UC.exec φ S C Z))
    {bZ fuel₁ fuel₂ : ℕ → List Bool → ℕ} {tA tS : ℕ → ℕ}
    (hZb : ∀ κ z, ProbOracleComp.IsQueryBounded (Z κ z) (bZ κ z))
    (hAb : ∀ κ, (A κ C).IsExtQueryBounded (tA κ)) (hSb : ∀ κ, (S κ C).IsExtQueryBounded (tS κ))
    (hf₁ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tA κ) ≤ fuel₁ κ z)
    (hf₂ : ∀ κ z, ucPullBridgeFuel (bZ κ z) (tS κ) ≤ fuel₂ κ z) :
    UC.Computational.Close
      (fun κ z => exec (ucTypedPushSystem π A C Z κ) z (fuel₁ κ z))
      (fun κ z => exec (ucTypedPushSystem φ S C Z κ) z (fuel₂ κ z)) :=
  (UC.Computational.Close.of_eval_eq fun κ z =>
    eval_exec_ucTypedPushSystem π A C Z κ z (hZb κ z) (hAb κ) (hf₁ κ z)).trans <|
    hclose.trans <| UC.Computational.Close.of_eval_eq fun κ z =>
      (eval_exec_ucTypedPushSystem φ S C Z κ z (hZb κ z) (hSb κ) (hf₂ κ z)).symm

/-- Lift a `Computational.sampled` plain-UC advantage bound into `ucTypedPushSystem` requiring
query and fuel bounds only on `(draw κ).eval.support`. -/
theorem typedPush_sampled_advantage_le {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
    {π : UC.Protocol n In Out NQ₁ NR₁} {φ : UC.Protocol n In Out NQ₂ NR₂}
    {A : UC.ExecAdversary n In Out NQ₁ NR₁ AdvQ AdvR}
    {S : UC.ExecAdversary n In Out NQ₂ NR₂ AdvQ AdvR} {C : Finset (Fin n)}
    {Z : UC.Environment n In Out AdvQ AdvR} {draw : UC.Computational.Sampler}
    {κ tA tS : ℕ} {bound : ℝ≥0}
    (hbd : Game.advantage (UC.Computational.sampled (UC.exec π A C Z) draw κ)
      (UC.Computational.sampled (UC.exec φ S C Z) draw κ) ≤ bound)
    {bZ : List Bool → ℕ} {fuel₁ fuel₂ : ℕ → List Bool → ℕ}
    (hZb : ∀ z ∈ (draw κ).eval.support, ProbOracleComp.IsQueryBounded (Z κ z) (bZ z))
    (hAb : (A κ C).IsExtQueryBounded tA) (hSb : (S κ C).IsExtQueryBounded tS)
    (hf₁ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tA ≤ fuel₁ κ z)
    (hf₂ : ∀ z ∈ (draw κ).eval.support, ucPullBridgeFuel (bZ z) tS ≤ fuel₂ κ z) :
    Game.advantage
      (UC.Computational.sampled (fun κ' z => exec (ucTypedPushSystem π A C Z κ') z (fuel₁ κ' z))
        draw κ)
      (UC.Computational.sampled (fun κ' z => exec (ucTypedPushSystem φ S C Z κ') z (fuel₂ κ' z))
        draw κ) ≤ bound := by
  dsimp only [UC.Computational.sampled] at hbd ⊢
  rwa [PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_ucTypedPushSystem π A C Z κ z (hZb z hz) hAb (hf₁ z hz),
      PMF.bind_congr_on_support _ _ _ fun z hz =>
        eval_exec_ucTypedPushSystem φ S C Z κ z (hZb z hz) hSb (hf₂ z hz)]

/-- Lift zero-error authenticated `GlobalPort.compose` emulation into `ucGTypedPushSystem`. -/
theorem typedPush_compose_auth_zero {n : ℕ} {I Q In Out NQ NR X Y U V Aq Ar : Type} {B : Q → Type}
    {D E : Set I} {G : UC.GlobalSetup (Stamped I B)} {owner : I → Option (Fin n)}
    {g : Polynomial ℕ} {ρ : UC.GlobalHybridProtocol n In Out NQ NR X Y (Inside E B)}
    {π φ : UC.GlobalProtocol n X Y U V (Inside D B)} {tρ : ℕ → ℕ} {tπ tφ : ℕ}
    (hcomp : AuthEmulatesWithin G owner (UC.GlobalPort.compose ρ π) (UC.GlobalPort.compose ρ φ) g 0)
    (hρ : ∀ κ C, (ρ κ C).IsExtQueryBounded (tρ κ)) (hπ : ∀ κ C, (π κ C).IsExtQueryBounded tπ)
    (hφ : ∀ κ C, (φ κ C).IsExtQueryBounded tφ)
    (A : ScopedAdv (D ∪ E) owner Aq Ar (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X U))
      (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Y V)) B) {pA : Polynomial ℕ} (hA : A.PolyBounded pA) :
    ∃ (S : ScopedAdv (D ∪ E) owner Aq Ar (UC.RoutedNetQ n In (NQ ⊕ UC.RoutedNetQ n X U))
        (UC.RoutedNetR Out (NR ⊕ UC.RoutedNetR Y V)) B) (pS : Polynomial ℕ),
      S.PolyBounded pS ∧ UC.SimPolyBound g pA pS ∧
      ∀ (C : Finset (Fin n)) (Z : UC.GlobalEnvironment n In Out Aq Ar
          (Inside (outside (D ∪ E) owner C) B)) {pZ : Polynomial ℕ}, Z.PolyBounded pZ →
        ∀ (κ : ℕ) (z : List Bool) {fuel₁ fuel₂ : ℕ},
          ucGPullBridgeFuel (pZ.eval κ) (pA.eval κ) (max (tρ κ) 1 * max tπ 1) ≤ fuel₁ →
          ucGPullBridgeFuel (pZ.eval κ) (pS.eval κ) (max (tρ κ) 1 * max tφ 1) ≤ fuel₂ →
          Game.advantage
            (exec (ucGTypedPushSystem G (bindTarget (inside (D ∪ E)) (UC.GlobalPort.compose ρ π))
              (routeAccess A) C (bindEnv (install (outside (D ∪ E) owner C)) Z) κ) z fuel₁).eval
            (exec (ucGTypedPushSystem G (bindTarget (inside (D ∪ E)) (UC.GlobalPort.compose ρ φ))
              (routeAccess S) C (bindEnv (install (outside (D ∪ E) owner C)) Z) κ) z fuel₂).eval
              = 0 := by
  obtain ⟨S, pS, hS, hSg, hadv⟩ := hcomp Aq Ar A pA hA
  refine ⟨S, pS, hS, hSg, fun C Z pZ hZ κ z fuel₁ fuel₂ hf₁ hf₂ => le_antisymm ?_ zero_le⟩
  have hZb := extQueryBounded_bindEnv (B := Stamped I B)
    (install (outside (D ∪ E) owner C)) (extQueryBounded_of_total (hZ κ z))
  exact (congrArg₂ Game.advantage
    (eval_exec_ucGTypedPushSystem G _ (routeAccess A) C _ κ z hZb
      (routeAccess_polyBounded hA κ C).isExtQueryBounded
      (extQueryBounded_globalPortCompose (hρ κ C) (hπ κ C)) hf₁)
    (eval_exec_ucGTypedPushSystem G _ (routeAccess S) C _ κ z hZb
      (routeAccess_polyBounded hS κ C).isExtQueryBounded
      (extQueryBounded_globalPortCompose (hρ κ C) (hφ κ C)) hf₂)).trans_le (hadv C Z pZ hZ κ z)

end ConcreteTransfers

/-! ### Adversary-free exact-fuel equivalences -/

section AdversaryFree

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type} {GSpec : ιG → Type}

/-- Embed a party-only program into `UC.execSpec n In Out AdvQ AdvR`. -/
@[expose] def liftPartyOnly {α : Type} (p : ProbOracleComp (UC.partySpec n In Out) α) :
    ProbOracleComp (UC.execSpec n In Out AdvQ AdvR) α :=
  ProbOracleComp.simulate
    (fun q => ProbOracleComp.query (spec := UC.execSpec n In Out AdvQ AdvR) (Sum.inl q)) p

/-- Embed a party/setup-only program into `UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec`. -/
@[expose] def liftPartyGlobal {α : Type}
    (p : ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) α) :
    ProbOracleComp (UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) α :=
  ProbOracleComp.simulate (fun q => match q with
    | .inl q => ProbOracleComp.query (spec := UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec)
        (Sum.inl (Sum.inl q))
    | .inr g => ProbOracleComp.query (spec := UC.execSpec n In Out AdvQ AdvR ⊕ₒ GSpec)
        (Sum.inr g)) p

/-- Scheduler-step cost for party/setup-only programs: `2 * (tP + 1)` per party query, `2` per
direct global-setup query, and `0` per private coin draw. -/
@[expose] def noAdvEnvCost (tP : ℕ) : ℕ ⊕ ((Fin n × In) ⊕ ιG) → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 2 * (tP + 1)
  | .inr (.inr _) => 2

local notation "LProt" => UC.Protocol n In Out NetQ NetR
local notation "LAdv" => UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR
local notation "LEnv" => UC.Environment n In Out AdvQ AdvR
local notation "GProt" => UC.GlobalProtocol n In Out NetQ NetR GSpec
local notation "GAdv" => UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec
local notation "GEnv" => UC.GlobalEnvironment n In Out AdvQ AdvR GSpec
local notation "GTS" => SchedulerState (ucGEnvSig n In Out AdvQ AdvR GSpec)
  (ucGNodeSig n In Out NetQ NetR AdvQ AdvR GSpec)

private abbrev lSt {π : LProt} {A : LAdv} {C : Finset (Fin n)} {Z : LEnv} {κ : ℕ}
    (sE : Option (UCEnvCont n In Out AdvQ AdvR))
    (sA : UCAdvState n In Out NetQ NetR AdvR (A κ C).State) (sP : (π κ C).State) :
    SystemState (ucTypedPushSystem π A C Z κ) :=
  ⟨sE, fun i => PushRole.casesOn i sA sP⟩

private abbrev gSt {G : UC.GlobalSetup GSpec} {π : GProt} {A : GAdv} {C : Finset (Fin n)}
    {Z : GEnv} {κ : ℕ} (sE : UCGEnvState n In Out AdvQ AdvR GSpec) (sG : (G κ).State)
    (sP : UCGProtoState Out NetR (π κ C).State GSpec)
    (sA : UCGAdvState n In Out NetQ NetR AdvR (A κ C).State GSpec) :
    SystemState (ucGTypedPushSystem G π A C Z κ) :=
  ⟨sE, fun i => GPushRole.casesOn i sG sP sA⟩

private theorem lSt_updP {π : LProt} {A : LAdv} {C : Finset (Fin n)} {Z : LEnv} {κ : ℕ}
    {sE sA sP sP'} : (lSt (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sA sP).updateNode
      .proto sP' = lSt sE sA sP' := congrArg _ (funext fun | .adv | .proto => rfl)

private theorem gSt_updG {G : UC.GlobalSetup GSpec} {π : GProt} {A : GAdv} {C : Finset (Fin n)}
    {Z : GEnv} {κ : ℕ} {sE sG sG' sP sA} :
    (gSt (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sG sP sA).updateNode
      .setup sG' = gSt sE sG' sP sA := congrArg _ (funext fun | .setup | .proto | .adv => rfl)

private theorem gSt_updP {G : UC.GlobalSetup GSpec} {π : GProt} {A : GAdv} {C : Finset (Fin n)}
    {Z : GEnv} {κ : ℕ} {sE sG sP sP' sA} :
    (gSt (G := G) (π := π) (A := A) (C := C) (Z := Z) (κ := κ) sE sG sP sA).updateNode
      .proto sP' = gSt sE sG sP' sA := congrArg _ (funext fun | .setup | .proto | .adv => rfl)

private theorem runOut_node {N : Type} [DecidableEq N] {eS : PortSig} {nS : N → PortSig}
    (S : TypedSystem eS nS) (f : ℕ) {ts : SchedulerState eS nS} {st : SystemState S}
    {i : N} {inp : PortInput (nS i)} {p rhs} (ho : ts.output = none) (ht : ts.token = .node i inp)
    (hh : i ∉ ts.halted) (hH : (S.comp i).handle inp (st.node i) = p)
    (hk : (p >>= fun x => (·.1.output) <$> runFrom S f (ts.stepNode S.wiring i x.1)
      (st.updateNode i x.2)) = rhs) :
    (·.1.output) <$> runFrom S (f + 1) ts st = rhs := by
  rw [runFrom_succ_node S f ho ht hh, hH, map_bind]
  exact hk

private theorem runOut_env {N : Type} [DecidableEq N] {eS : PortSig} {nS : N → PortSig}
    (S : TypedSystem eS nS) (f : ℕ) {ts : SchedulerState eS nS} {st : SystemState S}
    {d : EnvDelivery eS} {p rhs} (ho : ts.output = none) (ht : ts.token = .env d)
    (hH : S.env.handle d st.env = p)
    (hk : (p >>= fun x => (·.1.output) <$> runFrom S f (ts.stepEnv S.wiring x.1)
      { st with env := x.2 }) = rhs) :
    (·.1.output) <$> runFrom S (f + 1) ts st = rhs := by
  rw [runFrom_succ_env S f ho ht, hH, map_bind]
  exact hk

private theorem bind_pure_comp' {α β γ : Type} (p : ProbComp α) (f : α → β)
    (k : β → ProbComp γ) : (p >>= fun a => pure (f a)) >>= k = p >>= fun a => k (f a) := by
  simp only [bind_assoc, pure_bind]

private theorem advance_sample_bind {ι α : Type} {spec : ι → Type} (m : ℕ)
    (k : Fin (m + 1) → ProbOracleComp spec α) :
    UC.advance (ProbOracleComp.sample (ProbComp.unifFin m) >>= k) =
      ProbComp.unifFin m >>= fun a => UC.advance (k a) := by
  rw [ProbOracleComp.sample_unifFin, ← PFunctor.FreeM.bind_eq_bind]
  exact UC.advance_sample m k

private theorem advance_query_bind {ι α : Type} {spec : ι → Type} (q : ι)
    (k : spec q → ProbOracleComp spec α) :
    UC.advance (ProbOracleComp.query q >>= k) = pure (.wait q k) := by
  rw [← PFunctor.FreeM.bind_eq_bind]
  exact UC.advance_query q k

private theorem runOut_gSetup {G : UC.GlobalSetup GSpec} {π : GProt} {A : GAdv}
    {C : Finset (Fin n)} {Z : GEnv} {κ f : ℕ} {ts : GTS} {sE sG sP sA} (c : GCaller) (g : ιG)
    {rhs : GSpec g × (G κ).State → ProbComp (Option Bool)}
    (ho : ts.output = none) (hh : ts.halted = ∅) (ht : ts.token = .node .setup ⟨c, g⟩)
    (hk : ∀ y, (·.1.output) <$> runFrom (ucGTypedPushSystem G π A C Z κ) f
      (ts.stepNode (ucGTypedPushSystem G π A C Z κ).wiring .setup (.emit c ⟨g, y.1⟩))
      (gSt sE y.2 sP sA) = rhs y) :
    (·.1.output) <$> runFrom (ucGTypedPushSystem G π A C Z κ) (f + 1) ts (gSt sE sG sP sA) =
      Machine.closeProgram (((G κ).handle g).run sG) >>= rhs := by
  let S := ucGTypedPushSystem G π A C Z κ
  refine runOut_node S f ho ht (by simp [hh]) rfl ?_
  refine (bind_pure_comp' (Machine.closeProgram (((G κ).handle g).run sG))
    (fun y => (PushOutcome.emit (sig := ucGSetupSig GSpec) c ⟨g, y.1⟩, y.2)) _).trans ?_
  exact bind_congr fun y =>
    (congrArg (fun st => (·.1.output) <$> runFrom S f _ st) gSt_updG).trans (hk y)

private theorem exec_handle_party (π : LProt) (A : LAdv) (C : Finset (Fin n)) (κ : ℕ)
    (qp : Fin n × In) (sA : (A κ C).State) (sP : (π κ C).State) :
    ((UC.execMachine π A κ C).handle (.inl qp)).run (sA, sP) =
      (fun y => (y.1, (sA, y.2))) <$> ((UC.corruptRouter C (π κ C)).handle (.inl qp)).run sP := by
  let R := UC.corruptRouter C (π κ C)
  have h1 : R.runFrom ((StateT.lift (ProbOracleComp.query (Sum.inl qp))).run sA) sP =
      Prod.map (fun a => (a, sA)) _root_.id <$> (R.handle (.inl qp)).run sP := by
    rw [StateT.run_lift, bind_pure_comp]
    exact (Machine.runFrom_map R _ _ sP).trans (congrArg _ (Machine.runFrom_query R _ sP))
  change Equiv.prodAssoc _ _ _ <$> R.runFrom
    ((StateT.lift (ProbOracleComp.query (Sum.inl qp))).run sA) sP = _
  rw [h1, Functor.map_map]
  rfl

private theorem close_runFrom_query_map {ιE α : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) (q : ιE) (k : E q → ProbOracleComp E Bool) (s : M.State)
    {p : ProbOracleComp OracleSpec.empty α} {g : α → E q × M.State} {lhs : ProbComp (Option Bool)}
    (hh : (M.handle q).run s = g <$> p)
    (hlhs : lhs = Machine.closeProgram p >>= fun x =>
      (some ∘ Prod.fst) <$> Machine.closeProgram (M.runFrom (k (g x).1) (g x).2)) :
    lhs = (some ∘ Prod.fst) <$> Machine.closeProgram (M.runFrom (ProbOracleComp.query q >>= k) s) :=
  by
  have hr := (Machine.runFrom_bind M (ProbOracleComp.query q) k s).trans <|
    (congrArg (· >>= _) ((Machine.runFrom_query M q s).trans hh)).trans (bind_map_left _ _ _)
  rw [hlhs, hr, Machine.closeProgram_bind, map_bind]

private theorem runPartyOnly_out {π : LProt} {A : LAdv} {C : Finset (Fin n)} {Z : LEnv} {κ : ℕ}
    (q : ProbOracleComp (UC.partySpec n In Out) Bool) {b f : ℕ}
    {ts : SchedulerState (ucEnvSig n In Out AdvQ AdvR) (ucNodeSig n In Out NetQ NetR AdvQ AdvR)}
    {sA : (A κ C).State} {sP : (π κ C).State} (hq : ProbOracleComp.IsQueryBounded q b)
    (hf : 2 * b ≤ f) (ho : ts.output = none) (hh : ts.halted = ∅) :
    ((ucEnvAction <$> UC.advance (liftPartyOnly q)) >>= fun x => (·.1.output) <$>
      runFrom (ucTypedPushSystem π A C Z κ) f (ts.stepEnv (ucTypedPushSystem π A C Z κ).wiring x.1)
        (lSt x.2 (.idle sA) sP)) = (some ∘ Prod.fst) <$> Machine.closeProgram
          ((UC.execMachine π A κ C).runFrom (liftPartyOnly q) (sA, sP)) := by
  let S := ucTypedPushSystem π A C Z κ
  induction q using ProbOracleComp.induction generalizing b f ts sP with
  | pure a =>
    simp only [liftPartyOnly, ProbOracleComp.simulate_pure, UC.advance_pure, ucEnvAction,
      map_pure, pure_bind, runFrom_of_output_isSome, typed_push_simps, Option.isSome_some]
    rfl
  | sample_bind m k ih =>
    rw [show liftPartyOnly (ProbOracleComp.sample (ProbComp.unifFin m) >>= k) =
        ProbOracleComp.sample (ProbComp.unifFin m) >>= fun a => liftPartyOnly (k a) by
      simp [liftPartyOnly], advance_sample_bind,
      Machine.runFrom_sample_bind (UC.execMachine π A κ C) _ _ (sA, sP)]
    simp only [map_bind, bind_assoc, Machine.closeProgram_bind, Machine.closeProgram_sample]
    exact bind_congr fun a =>
      ih a (by simpa using (OracleComp.IsCostBounded.liftBind_iff.mp hq).2 a) hf ho hh
  | query_bind qp k ih =>
    obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    simp only [Sum.elim_inr] at hle hk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    rw [show liftPartyOnly (ProbOracleComp.query qp >>= k) = ProbOracleComp.query (.inl qp) >>=
        fun a => liftPartyOnly (k a) by simp [liftPartyOnly], advance_query_bind, map_pure,
      pure_bind]
    dsimp only [ucEnvAction]
    refine close_runFrom_query_map (UC.execMachine π A κ C) (.inl qp) _ (sA, sP)
      (exec_handle_party π A C κ qp sA sP) <|
      runOut_node S (f' + 1) (ts := ts.stepEnv S.wiring _) (by simp [typed_push_simps, ho])
        rfl (by simp [typed_push_simps, hh]) rfl <| (bind_pure_comp'
          (Machine.closeProgram (((UC.corruptRouter C (π κ C)).handle (.inl qp)).run sP))
          (fun y => (PushOutcome.emit (sig := ucProtoSig n In Out NetQ NetR) .partyReply y.1, y.2))
          _).trans <| bind_congr fun y => (congrArg (fun st => (·.1.output) <$>
            runFrom S (f' + 1) _ st) lSt_updP).trans <| runOut_env S f'
              (by simp [typed_push_simps, ho]) rfl rfl (ih y.1 (hk y.1) (by omega)
                (by simp [typed_push_simps, ho]) (by simp [typed_push_simps, hh]))

/-- Exact-fuel pull-to-push equivalence for plain-UC environments built solely from party queries
(`liftPartyOnly p`), requiring no query bound on `A` and only `2 * bZ + 1 ≤ fuel`. -/
theorem eval_run_ucTypedPush_of_partyOnly (π : LProt) (A : LAdv) (C : Finset (Fin n))
    (Z : LEnv) (κ : ℕ) (z : List Bool) (p : ProbOracleComp (UC.partySpec n In Out) Bool)
    (hZ : Z κ z = liftPartyOnly p) {bZ fuel : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p bZ) (hfuel : 2 * bZ + 1 ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval.map some := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  have hrhs : (UC.exec π A C Z κ z).eval = (A κ C).init.eval.bind fun sA =>
      (π κ C).init.eval.bind fun sP =>
        (Prod.fst <$> Machine.closeProgram ((UC.execMachine π A κ C).runFrom (Z κ z) (sA, sP))).eval
      := by
    rw [UC.exec, Machine.eval_run_eq_bind_closeEval]
    dsimp only [UC.execMachine, Machine.comp, UC.liftAdversary, Machine.liftRight, UC.corruptRouter,
      Machine.closeEval]
    simp only [pmf_norm]
    exact PMF.bind_comm _ _ _
  rw [hrhs, hZ, eval_run, eval_init_ucTypedPushSystem]
  simp only [pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun sA => congrArg _ (funext fun sP => ?_))
  have h := runOut_env (ucTypedPushSystem π A C Z κ) f' (ts := SchedulerState.initial z)
    (st := lSt none (.idle sA) sP) rfl rfl (by simp [ucTypedPushSystem, execSystem, ucEnvComp, hZ])
    (runPartyOnly_out (b := bZ) p hp (by omega) rfl rfl)
  simpa only [ProbComp.eval_map, Function.comp_def] using congrArg ProbComp.eval h

/-- `exec` corollary of `eval_run_ucTypedPush_of_partyOnly`. -/
theorem eval_exec_ucTypedPush_of_partyOnly (π : LProt) (A : LAdv) (C : Finset (Fin n))
    (Z : LEnv) (κ : ℕ) (z : List Bool) (p : ProbOracleComp (UC.partySpec n In Out) Bool)
    (hZ : Z κ z = liftPartyOnly p) {bZ fuel : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p bZ) (hfuel : 2 * bZ + 1 ≤ fuel) :
    (exec (ucTypedPushSystem π A C Z κ) z fuel).eval = (UC.exec π A C Z κ z).eval := by
  rw [eval_exec, eval_run_ucTypedPush_of_partyOnly π A C Z κ z p hZ hp hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- Zero timeout mass for `liftPartyOnly` runs at fuel `≥ 2 * bZ + 1`. -/
theorem eval_run_partyOnly_none_zero (π : LProt) (A : LAdv) (C : Finset (Fin n))
    (Z : LEnv) (κ : ℕ) (z : List Bool) (p : ProbOracleComp (UC.partySpec n In Out) Bool)
    (hZ : Z κ z = liftPartyOnly p) {bZ fuel : ℕ}
    (hp : ProbOracleComp.IsQueryBounded p bZ) (hfuel : 2 * bZ + 1 ≤ fuel) :
    (run (ucTypedPushSystem π A C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucTypedPush_of_partyOnly π A C Z κ z p hZ hp hfuel, PMF.map_apply]
  simp

private theorem gExec_handle_party (G : UC.GlobalSetup GSpec) (π : GProt) (A : GAdv)
    (C : Finset (Fin n)) (κ : ℕ) (qp : Fin n × In) (sA : (A κ C).State) (sP : (π κ C).State)
    (sG : (G κ).State) :
    ((UC.gExecMachine G π A κ C).handle (.inl (.inl qp))).run ((sA, sP), sG) =
      (fun x => (x.1.1, (sA, x.1.2), x.2)) <$>
        (G κ).runFrom (((UC.routeCorrupt C (π κ C)).handle (.inl qp)).run sP) sG := by
  let M := UC.shareRight (UC.routeCorrupt C (π κ C))
  have h1 : M.runFrom ((StateT.lift (ProbOracleComp.query (.inl (.inl qp)))).run sA) sP =
      Prod.map (fun a => (a, sA)) _root_.id <$> (M.handle (.inl (.inl qp))).run sP := by
    rw [StateT.run_lift, bind_pure_comp]
    exact (Machine.runFrom_map M _ _ sP).trans (congrArg _ (Machine.runFrom_query M _ sP))
  change Equiv.prodAssoc _ _ _ <$> (G κ).runFrom (Equiv.prodAssoc _ _ _ <$>
    M.runFrom ((StateT.lift (ProbOracleComp.query (Sum.inl (Sum.inl qp)))).run sA) sP) sG = _
  rw [h1, Functor.map_map, Machine.runFrom_map, Functor.map_map]
  rfl

private theorem liftPG_inl (qp : Fin n × In)
    (k : Option Out → ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) Bool) :
    liftPartyGlobal (AdvQ := AdvQ) (AdvR := AdvR) (ProbOracleComp.query (.inl qp) >>= k) =
      ProbOracleComp.query (.inl (.inl qp)) >>= fun o => liftPartyGlobal (k o) := by
  simp [liftPartyGlobal]

private theorem liftPG_inr (g : ιG)
    (k : GSpec g → ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) Bool) :
    liftPartyGlobal (AdvQ := AdvQ) (AdvR := AdvR) (ProbOracleComp.query (.inr g) >>= k) =
      ProbOracleComp.query (.inr g) >>= fun o => liftPartyGlobal (k o) := by
  simp [liftPartyGlobal]

private theorem runOut_gProto {G : UC.GlobalSetup GSpec} {π : GProt} {A : GAdv} {C : Finset (Fin n)}
    {Z : GEnv} {κ f : ℕ} {ts : GTS} {sE sG sP sA inp sub rhs} (ho : ts.output = none)
    (ht : ts.token = .node .proto inp) (hh : ts.halted = ∅)
    (hH : ((ucGTypedPushSystem G π A C Z κ).comp .proto).handle inp sP =
      ucGProtoPartyAction <$> UC.advance sub)
    (hk : ((ucGProtoPartyAction <$> UC.advance sub) >>= fun x => (·.1.output) <$>
      runFrom (ucGTypedPushSystem G π A C Z κ) f
        (ts.stepNode (ucGTypedPushSystem G π A C Z κ).wiring .proto x.1) (gSt sE sG x.2 sA))
        = rhs) :
    (·.1.output) <$> runFrom (ucGTypedPushSystem G π A C Z κ) (f + 1) ts (gSt sE sG sP sA) = rhs :=
  runOut_node (ucGTypedPushSystem G π A C Z κ) f ho ht (by simp [hh]) hH <| (bind_congr fun _ =>
    congrArg (fun st => (·.1.output) <$> runFrom _ f _ st) gSt_updP).trans hk

private theorem runGProtoParty_out {G : UC.GlobalSetup GSpec} {π : GProt} {A : GAdv}
    {C : Finset (Fin n)} {Z : GEnv} {κ bP rem f : ℕ} {ts : GTS} {sE sG sA} {cont}
    (sub : ProbOracleComp GSpec (Option Out × (π κ C).State))
    (hsub : ProbOracleComp.IsQueryBounded sub bP) (hf : 2 * bP + rem ≤ f)
    (ho : ts.output = none) (hh : ts.halted = ∅)
    (hOut : ∀ o sP' sG' f' (ts' : GTS), ts'.output = none → ts'.halted = ∅ → rem ≤ f' →
      (·.1.output) <$> runFrom (ucGTypedPushSystem G π A C Z κ) f'
        (ts'.stepNode (ucGTypedPushSystem G π A C Z κ).wiring .proto (.emit .partyReply o))
        (gSt sE sG' (.idle sP') sA) = cont ((o, sP'), sG')) :
    ((ucGProtoPartyAction <$> UC.advance sub) >>= fun x => (·.1.output) <$>
      runFrom (ucGTypedPushSystem G π A C Z κ) f
        (ts.stepNode (ucGTypedPushSystem G π A C Z κ).wiring .proto x.1) (gSt sE sG x.2 sA)) =
      Machine.closeProgram ((G κ).runFrom sub sG) >>= cont := by
  induction sub using ProbOracleComp.induction generalizing bP f ts sG with
  | pure r => simpa only [UC.advance_pure, ucGProtoPartyAction, map_pure, pure_bind,
      Machine.runFrom_pure, Machine.closeProgram_pure] using hOut r.1 r.2 sG f ts ho hh (by omega)
  | sample_bind m k ih =>
    rw [advance_sample_bind, map_bind, bind_assoc, Machine.runFrom_sample_bind,
      Machine.closeProgram_bind, Machine.closeProgram_sample, bind_assoc]
    exact bind_congr fun a =>
      ih a (by simpa using (OracleComp.IsCostBounded.liftBind_iff.mp hsub).2 a) hf ho hh
  | query_bind g k ih =>
    obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hsub
    simp only [Sum.elim_inr] at hle hk
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
    rw [advance_query_bind, map_pure, pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      Machine.closeProgram_bind, bind_assoc]
    dsimp only [ucGProtoPartyAction]
    exact runOut_gSetup .proto g (by simp [typed_push_simps, ho]) (by simp [typed_push_simps, hh])
      rfl fun y => runOut_gProto (by simp [typed_push_simps, ho]) rfl
        (by simp [typed_push_simps, hh]) (by simp [ucGTypedPushSystem, gExecSystem, ucGProtoComp])
        (ih y.1 (hk y.1) (by omega) (by simp [typed_push_simps, ho])
          (by simp [typed_push_simps, hh]))

private theorem runPartyGlobal_out {G : UC.GlobalSetup GSpec} {π : GProt} {A : GAdv}
    {C : Finset (Fin n)} {Z : GEnv} {κ tP b f : ℕ} {ts : GTS} {sG : (G κ).State}
    {sP : (π κ C).State} {sA : (A κ C).State}
    (q : ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) Bool)
    (hP : (π κ C).IsExtQueryBounded tP) (hq : OracleComp.IsCostBounded (noAdvEnvCost tP) q b)
    (hf : b ≤ f) (ho : ts.output = none) (hh : ts.halted = ∅) :
    ((ucGEnvAction <$> UC.advance (liftPartyGlobal q)) >>= fun x => (·.1.output) <$>
      runFrom (ucGTypedPushSystem G π A C Z κ) f
        (ts.stepEnv (ucGTypedPushSystem G π A C Z κ).wiring x.1)
        (gSt x.2 sG (.idle sP) (.idle sA))) = (some ∘ Prod.fst) <$> Machine.closeProgram
          ((UC.gExecMachine G π A κ C).runFrom (liftPartyGlobal q) ((sA, sP), sG)) := by
  let S := ucGTypedPushSystem G π A C Z κ
  induction q using ProbOracleComp.induction generalizing b f ts sG sP with
  | pure a =>
    simp only [liftPartyGlobal, ProbOracleComp.simulate_pure, UC.advance_pure, ucGEnvAction,
      map_pure, pure_bind, runFrom_of_output_isSome, typed_push_simps, Option.isSome_some]
    rfl
  | sample_bind m k ih =>
    rw [show liftPartyGlobal (ProbOracleComp.sample (ProbComp.unifFin m) >>= k) =
        ProbOracleComp.sample (ProbComp.unifFin m) >>= fun a => liftPartyGlobal (k a) by
      simp [liftPartyGlobal], advance_sample_bind,
      Machine.runFrom_sample_bind (UC.gExecMachine G π A κ C) _ _ ((sA, sP), sG)]
    simp only [map_bind, bind_assoc, Machine.closeProgram_bind, Machine.closeProgram_sample]
    exact bind_congr fun a => ih a (by simpa [noAdvEnvCost] using
      (OracleComp.IsCostBounded.liftBind_iff.mp hq).2 a) hf ho hh
  | query_bind u k ih =>
    obtain ⟨hle, hk⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    rcases u with qp | g <;> simp only [noAdvEnvCost] at hle hk
    · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [liftPG_inl, advance_query_bind, map_pure, pure_bind]
      dsimp only [ucGEnvAction]
      exact close_runFrom_query_map (UC.gExecMachine G π A κ C) (.inl (.inl qp)) _ ((sA, sP), sG)
        (gExec_handle_party G π A C κ qp sA sP sG) <| runOut_gProto (by simp [typed_push_simps, ho])
          rfl (by simp [typed_push_simps, hh]) rfl <| runGProtoParty_out _ (bP := tP)
            (rem := b - (2 * tP + 2) + 1) (UC.isCostBounded_routeCorrupt C hP (.inl qp) sP)
            (by omega) (by simp [typed_push_simps, ho]) (by simp [typed_push_simps, hh])
            fun o _ _ g' _ ho' hh' hg' => by
              obtain ⟨g'', rfl⟩ : ∃ g'', g' = g'' + 1 := ⟨g' - 1, by omega⟩
              exact runOut_env S g'' (by simp [typed_push_simps, ho']) rfl rfl (ih o (hk o)
                (by omega) (by simp [typed_push_simps, ho']) (by simp [typed_push_simps, hh']))
    · obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
      rw [liftPG_inr, advance_query_bind, map_pure, pure_bind]
      dsimp only [ucGEnvAction]
      exact close_runFrom_query_map (UC.gExecMachine G π A κ C) (.inr g) _ ((sA, sP), sG)
        (UC.gExecMachine_handle_setup G π A κ C g ((sA, sP), sG)) <| runOut_gSetup .env g
          (by simp [typed_push_simps, ho]) (by simp [typed_push_simps, hh]) rfl fun y =>
            runOut_env S f' (by simp [typed_push_simps, ho]) rfl
              (by simp [S, ucGTypedPushSystem, gExecSystem, ucGEnvComp]) (ih y.1 (hk y.1) (by omega)
                (by simp [typed_push_simps, ho]) (by simp [typed_push_simps, hh]))

private theorem eval_gExec_bind (G : UC.GlobalSetup GSpec) (π : GProt) (A : GAdv)
    (C : Finset (Fin n)) (Z : GEnv) (κ : ℕ) (z : List Bool) :
    (UC.GlobalExec G π A C Z κ z).eval = (G κ).init.eval.bind fun sG =>
      (π κ C).init.eval.bind fun sP => (A κ C).init.eval.bind fun sA => (Prod.fst <$>
        Machine.closeProgram ((UC.gExecMachine G π A κ C).runFrom (Z κ z) ((sA, sP), sG))).eval :=
  by
  rw [UC.GlobalExec, Machine.eval_run_eq_bind_closeEval]
  dsimp only [UC.gExecMachine, Machine.comp, UC.gLiftAdversary, UC.shareRight, UC.routeCorrupt,
    Machine.closeEval]
  simp only [pmf_norm]

/-- Exact-fuel equivalence for global-setup `liftPartyGlobal p` environments (`c + 1 ≤ fuel`). -/
theorem eval_run_ucGTypedPush_of_partyGlobal (G : UC.GlobalSetup GSpec) (π : GProt) (A : GAdv)
    (C : Finset (Fin n)) (Z : GEnv) (κ : ℕ) (z : List Bool)
    (p : ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) Bool) (hZ : Z κ z = liftPartyGlobal p)
    {tP c fuel : ℕ} (hP : (π κ C).IsExtQueryBounded tP)
    (hp : OracleComp.IsCostBounded (noAdvEnvCost tP) p c) (hfuel : c + 1 ≤ fuel) :
    (run (ucGTypedPushSystem G π A C Z κ) z fuel).eval =
      (UC.GlobalExec G π A C Z κ z).eval.map some := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [eval_gExec_bind, hZ, eval_run, eval_init_ucGTypedPushSystem]
  simp only [pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun sG => congrArg _ (funext fun sP =>
    congrArg _ (funext fun sA => ?_)))
  simpa only [ProbComp.eval_map, Function.comp_def] using congrArg ProbComp.eval
    (runOut_env (ucGTypedPushSystem G π A C Z κ) f' (ts := SchedulerState.initial z)
      (st := gSt .fresh sG (.idle sP) (.idle sA)) rfl rfl
      (by simp [ucGTypedPushSystem, gExecSystem, ucGEnvComp, hZ])
      (runPartyGlobal_out (b := c) p hP hp (by omega) rfl rfl))

/-- `exec` corollary of `eval_run_ucGTypedPush_of_partyGlobal`. -/
theorem eval_exec_ucGTypedPush_of_partyGlobal (G : UC.GlobalSetup GSpec) (π : GProt) (A : GAdv)
    (C : Finset (Fin n)) (Z : GEnv) (κ : ℕ) (z : List Bool)
    (p : ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) Bool) (hZ : Z κ z = liftPartyGlobal p)
    {tP c fuel : ℕ} (hP : (π κ C).IsExtQueryBounded tP)
    (hp : OracleComp.IsCostBounded (noAdvEnvCost tP) p c) (hfuel : c + 1 ≤ fuel) :
    (exec (ucGTypedPushSystem G π A C Z κ) z fuel).eval = (UC.GlobalExec G π A C Z κ z).eval := by
  rw [eval_exec, eval_run_ucGTypedPush_of_partyGlobal G π A C Z κ z p hZ hP hp hfuel, PMF.map_comp]
  exact PMF.map_id _

/-- Zero timeout mass for `liftPartyGlobal` runs at fuel `≥ c + 1`. -/
theorem eval_run_partyGlobal_none_zero (G : UC.GlobalSetup GSpec) (π : GProt) (A : GAdv)
    (C : Finset (Fin n)) (Z : GEnv) (κ : ℕ) (z : List Bool)
    (p : ProbOracleComp (UC.partySpec n In Out ⊕ₒ GSpec) Bool) (hZ : Z κ z = liftPartyGlobal p)
    {tP c fuel : ℕ} (hP : (π κ C).IsExtQueryBounded tP)
    (hp : OracleComp.IsCostBounded (noAdvEnvCost tP) p c) (hfuel : c + 1 ≤ fuel) :
    (run (ucGTypedPushSystem G π A C Z κ) z fuel).eval none = 0 := by
  rw [eval_run_ucGTypedPush_of_partyGlobal G π A C Z κ z p hZ hP hp hfuel, PMF.map_apply]
  simp

end AdversaryFree

/-! ### Fuel-timeout stepping helpers for sharpness witnesses -/

section FuelSharpness

/-- Lowering fuel below a sure-timeout threshold `f₀` keeps `run S z f` equal to `PMF.pure none`.
-/
theorem eval_run_eq_pure_none_of_le {Node : Type} [DecidableEq Node] [FinEnum Node]
    {envSig : PortSig} {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) (z : List Bool)
    {f f₀ : ℕ} (hle : f ≤ f₀) (h0 : (run S z f₀).eval = PMF.pure none) :
    (run S z f).eval = PMF.pure none := by
  ext (_ | b)
  · rw [PMF.pure_apply, ite_eq_left rfl]
    exact le_antisymm (PMF.coe_le_one _ _) (by simpa [h0] using eval_run_none_antitone S z hle)
  · rw [PMF.pure_apply, ite_eq_right (by simp)]
    exact le_antisymm ((eval_run_some_mono S z hle b).trans (by simp [h0])) zero_le

/-- One scheduler step on a non-halted node with `ts.output = none` still outputs `none`. -/
theorem eval_runFrom_node_one_none {Node : Type} [DecidableEq Node] {envSig : PortSig}
    {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) {ts : SchedulerState envSig nodeSig}
    {i : Node} {inp : PortInput (nodeSig i)} (st : SystemState S)
    (ho : ts.output = none) (ht : ts.token = .node i inp) (hh : i ∉ ts.halted) :
    (runFrom S 1 ts st).eval.map (·.1.output) = PMF.pure none := by
  rw [runFrom_succ_node S 0 ho ht hh]
  simp only [runFrom_zero, pmf_norm]
  exact (PMF.bind_congr_on_support _ _ _ fun o _ => by
    cases o.1 <;> exact congrArg PMF.pure ho).trans (PMF.bind_const _ _)

/-- Step a non-halted node when every supported outcome leads to `PMF.pure out`. -/
theorem eval_runFrom_node_support_pure {Node : Type} [DecidableEq Node] {envSig : PortSig}
    {nodeSig : Node → PortSig} (S : TypedSystem envSig nodeSig) (f : ℕ)
    {ts : SchedulerState envSig nodeSig} {i : Node} {inp : PortInput (nodeSig i)}
    {st : SystemState S} {out : Option Bool}
    (ho : ts.output = none) (ht : ts.token = .node i inp) (hh : i ∉ ts.halted)
    (hk : ∀ x ∈ ((S.comp i).handle inp (st.node i)).eval.support,
      (runFrom S f (ts.stepNode S.wiring i x.1) (st.updateNode i x.2)).eval.map (·.1.output) =
        PMF.pure out) :
    (runFrom S (f + 1) ts st).eval.map (·.1.output) = PMF.pure out := by
  rw [runFrom_succ_node S f ho ht hh, ProbComp.eval_bind, PMF.map_bind]
  exact (PMF.bind_congr_on_support _ _ _ hk).trans (PMF.bind_const _ _)

/-- Unfold initialization and the initial `.start z` environment step of `ucTypedPushSystem`. -/
theorem eval_run_ucTypedPush_of_start {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ f : ℕ) (z : List Bool)
    {eOut e'} {out : Option Bool}
    (hstart : (ucEnvComp Z κ).handle (.start z) none = pure (eOut, e'))
    (hbody : ∀ sA ∈ (A κ C).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support,
      (runFrom (ucTypedPushSystem π A C Z κ) f
        ((SchedulerState.initial z).stepEnv (ucTypedPushSystem π A C Z κ).wiring eOut)
        ⟨e', fun i => PushRole.casesOn i (UCAdvState.idle sA) sP⟩).eval.map (·.1.output) =
        PMF.pure out) :
    (run (ucTypedPushSystem π A C Z κ) z (f + 1)).eval = PMF.pure out := by
  rw [eval_run]
  refine (PMF.bind_congr_on_support _ _ _ fun _ hst => ?_).trans (PMF.bind_const _ _)
  rw [eval_init_ucTypedPushSystem] at hst
  supp_cases hst with ⟨sA, hsA, sP, hsP, rfl⟩
  rw [runFrom_succ_env_of_pure _ f rfl rfl hstart]
  exact hbody sA hsA sP hsP

/-- Timeout at fuel `4` in `ucTypedPushSystem` whenever `Z` makes two deterministic consecutive
party queries before deciding. -/
theorem eval_run_twoParty_four_none {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : UC.Protocol n In Out NetQ NetR) (A : UC.ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (C : Finset (Fin n)) (Z : UC.Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    {q₁ : Fin n × In} {q₂ : Option Out → Fin n × In} {e₁} {e₂ : Option Out → _}
    (h1 : (ucEnvComp Z κ).handle (.start z) none = pure (.emit .partyQuery q₁, e₁))
    (h2 : ∀ r, (ucEnvComp Z κ).handle (.deliver ⟨.partyReply, r⟩) e₁ =
      pure (.emit .partyQuery (q₂ r), e₂ r)) :
    (run (ucTypedPushSystem π A C Z κ) z 4).eval = PMF.pure none := by
  let S := ucTypedPushSystem π A C Z κ
  refine eval_run_ucTypedPush_of_start π A C Z κ 3 z h1 fun sA _ sP _ =>
    eval_runFrom_node_support_pure S 2 rfl rfl (Finset.notMem_empty _) fun x hx => ?_
  simp only [S, ucTypedPushSystem, execSystem, ucProtoComp, bind_pure_comp, ProbComp.eval_map] at hx
  supp_cases hx with ⟨⟨r, sP'⟩, _, rfl⟩
  rw [runFrom_succ_env_of_pure S 1 (d := .deliver ⟨.partyReply, r⟩) rfl rfl
    (show S.env.handle _ ((SystemState.mk (S := S) e₁
      (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP)).updateNode .proto sP').env = _
      from h2 r)]
  exact eval_runFrom_node_one_none S _ rfl rfl (Finset.notMem_empty _)

/-- Unfold initialization and the initial `.start z` environment step of `ucGTypedPushSystem`. -/
theorem eval_run_ucGTypedPush_of_start {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ f : ℕ) (z : List Bool)
    {eOut e'} {out : Option Bool}
    (hstart : (ucGEnvComp Z κ).handle (.start z) .fresh = pure (eOut, e'))
    (hbody : ∀ sG ∈ (G κ).init.eval.support, ∀ sP ∈ (π κ C).init.eval.support,
      ∀ sA ∈ (A κ C).init.eval.support,
        (runFrom (ucGTypedPushSystem G π A C Z κ) f
          ((SchedulerState.initial z).stepEnv (ucGTypedPushSystem G π A C Z κ).wiring eOut)
          ⟨e', fun i => GPushRole.casesOn i sG (.idle sP) (.idle sA)⟩).eval.map (·.1.output) =
          PMF.pure out) :
    (run (ucGTypedPushSystem G π A C Z κ) z (f + 1)).eval = PMF.pure out := by
  rw [eval_run]
  refine (PMF.bind_congr_on_support _ _ _ fun _ hst => ?_).trans (PMF.bind_const _ _)
  rw [eval_init_ucGTypedPushSystem] at hst
  supp_cases hst with ⟨sG, hsG, sP, hsP, sA, hsA, rfl⟩
  rw [runFrom_succ_env_of_pure _ f rfl rfl hstart]
  exact hbody sG hsG sP hsP sA hsA

private theorem eval_gExec_map_true {n : ℕ} {In Out NetQ NetR AdvQ AdvR ιG α : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    (A : UC.GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR GSpec) (C : Finset (Fin n))
    (Z : UC.GlobalEnvironment n In Out AdvQ AdvR GSpec) (κ : ℕ) (z : List Bool)
    (p : ProbOracleComp _ α) (hZ : Z κ z = (fun _ => true) <$> p) :
    (UC.GlobalExec G π A C Z κ z).eval = PMF.pure true := by
  rw [UC.GlobalExec, hZ, Machine.run, Machine.link]
  simp only [Machine.runFrom_map, Functor.map_map, Prod.map_fst]
  rw [← map_bind, Machine.closeProgram_map, ProbComp.eval_map]
  exact PMF.map_const _ _

/-- One-query global-setup probe sending corrupted-party input `.inl (i, x)` through the adversary
port and deciding `true`. -/
@[expose] def gAdvPartyProbeEnv {n : ℕ} {In Out NetQ NetR ιG : Type} {GSpec : ιG → Type}
    (i : Fin n) (x : In) :
    UC.GlobalEnvironment n In Out (UC.RoutedNetQ n In NetQ) (UC.RoutedNetR Out NetR) GSpec :=
  fun _ _ => (fun _ => true) <$> ProbOracleComp.query (.inl (.inr (.inl (i, x))))

private theorem gAdvPartyProbeEnv_isQueryBounded {n : ℕ} {In Out NetQ NetR ιG : Type}
    {GSpec : ιG → Type} (i : Fin n) (x : In) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (gAdvPartyProbeEnv (Out := Out) (NetQ := NetQ) (NetR := NetR) (GSpec := GSpec) i x κ z) 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)

/-- Timeout at fuel `4` on `gAdvPartyProbeEnv i x` (`i ∈ C`) for any global protocol `π` whose
party handler emits no setup query. -/
theorem eval_run_gAdvPartyProbe_four_none {n : ℕ} {In Out NetQ NetR ιG : Type} {GSpec : ιG → Type}
    (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C) (x : In) (κ : ℕ) (z : List Bool)
    (h0 : (π κ C).IsExtQueryBounded 0) :
    (run (ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C
      (gAdvPartyProbeEnv i x) κ) z 4).eval = PMF.pure none := by
  let S := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C (gAdvPartyProbeEnv i x) κ
  refine eval_run_ucGTypedPush_of_start G π _ C _ κ 3 z rfl fun _ _ sP _ _ _ => ?_
  rw [runFrom_succ_node_of_pure S 2 (i := .adv) rfl rfl (Finset.notMem_empty _) rfl]
  refine eval_runFrom_node_support_pure S 1 rfl rfl (Finset.notMem_empty _) fun _ hy => ?_
  simp only [S, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
    Function.update, reduceCtorEq, ↓reduceDIte, UC.routeCorrupt, UC.routeNet, hi, ↓reduceIte,
    ProbComp.eval_map] at hy
  supp_cases hy with ⟨cs, hcs, rfl⟩
  cases cs with
  | done _ => exact eval_runFrom_node_one_none S _ rfl rfl (Finset.notMem_empty _)
  | wait _ _ =>
    have hmap : ProbOracleComp.IsQueryBounded
        ((Prod.map (Sum.inl : Option Out → UC.RoutedNetR Out NetR) id) <$>
          ((π κ C).handle (.inl (i, x))).run sP) 0 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (h0 (.inl (i, x)) sP)
    rw [StateT.run_map] at hcs
    exact absurd (UC.mem_support_advance_wait_isCostBounded hmap hcs).1 (by simp)

/-- Timeout at fuel `6` on `gAdvPartyProbeEnv i x` (`i ∈ C`) when `π` makes one setup query `g₁`
and returns `ret r` in `0` more setup queries. -/
theorem eval_run_gAdvPartyProbe_six_none {n : ℕ} {In Out NetQ NetR ιG : Type} {GSpec : ιG → Type}
    (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C) (x : In) (κ : ℕ) (z : List Bool)
    (g₁ : ιG) (ret : GSpec g₁ → (π κ C).State → Option Out × (π κ C).State)
    (hstep : ∀ sP, ((π κ C).handle (.inl (i, x))).run sP =
      ProbOracleComp.query g₁ >>= fun r => pure (ret r sP)) :
    (run (ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C
      (gAdvPartyProbeEnv i x) κ) z 6).eval = PMF.pure none := by
  let S := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C (gAdvPartyProbeEnv i x) κ
  refine eval_run_ucGTypedPush_of_start G π _ C _ κ 5 z rfl fun _ _ sP _ _ _ => ?_
  rw [runFrom_succ_node_of_pure S 4 (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_node_of_pure S 3 (i := .proto) rfl rfl (Finset.notMem_empty _)
      (out := .emit .globalQuery g₁) (s' := .waitingNet g₁ fun r => pure (Prod.map Sum.inl id
        (ret r sP))) (by
        simp only [S, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
          Function.update, reduceCtorEq, ↓reduceDIte, UC.routeCorrupt, UC.routeNet, hi, ↓reduceIte,
          StateT.run_map, hstep sP]
        rfl)]
  refine eval_runFrom_node_support_pure S 2 rfl rfl (Finset.notMem_empty _) fun _ hy => ?_
  simp only [S, ucGTypedPushSystem, gExecSystem, ucGSetupComp, bind_pure_comp,
    ProbComp.eval_map] at hy
  supp_cases hy with ⟨⟨_, _⟩, _, rfl⟩
  rw [runFrom_succ_node_of_pure S 1 (i := .proto) rfl rfl (Finset.notMem_empty _)
    (out := .emit .netReply (Sum.inl _)) (by
      dsimp only [S, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
        Function.update]
      simp only [reduceCtorEq, ↓reduceDIte]
      rfl)]
  exact eval_runFrom_node_one_none S _ rfl rfl (Finset.notMem_empty _)

/-- Timeout at fuel `8` on `gAdvPartyProbeEnv i x` (`i ∈ C`) when `π` makes two sequential setup
queries `g₁` and `g₂ r₁` (with no intervening coins) and returns `ret r₁ r₂`. -/
theorem eval_run_gAdvPartyProbe_eight_none {n : ℕ} {In Out NetQ NetR ιG : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec) (π : UC.GlobalProtocol n In Out NetQ NetR GSpec)
    {C : Finset (Fin n)} {i : Fin n} (hi : i ∈ C) (x : In) (κ : ℕ) (z : List Bool)
    (g₁ : ιG) (g₂ : GSpec g₁ → ιG)
    (ret : ∀ r₁, GSpec (g₂ r₁) → (π κ C).State → Option Out × (π κ C).State)
    (hstep : ∀ sP, ((π κ C).handle (.inl (i, x))).run sP =
      ProbOracleComp.query g₁ >>= fun r₁ => ProbOracleComp.query (g₂ r₁) >>= fun r₂ =>
        pure (ret r₁ r₂ sP)) :
    (run (ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C
      (gAdvPartyProbeEnv i x) κ) z 8).eval = PMF.pure none := by
  let S := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) C (gAdvPartyProbeEnv i x) κ
  refine eval_run_ucGTypedPush_of_start G π _ C _ κ 7 z rfl fun _ _ sP _ _ _ => ?_
  rw [runFrom_succ_node_of_pure S 6 (i := .adv) rfl rfl (Finset.notMem_empty _) rfl,
    runFrom_succ_node_of_pure S 5 (i := .proto) rfl rfl (Finset.notMem_empty _)
      (out := .emit .globalQuery g₁) (s' := .waitingNet g₁ fun r₁ =>
        Prod.map Sum.inl id <$> (ProbOracleComp.query (g₂ r₁) >>= fun r₂ => pure (ret r₁ r₂ sP)))
      (by
        simp only [S, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
          Function.update, reduceCtorEq, ↓reduceDIte, UC.routeCorrupt, UC.routeNet, hi, ↓reduceIte,
          StateT.run_map, hstep sP]
        rfl)]
  refine eval_runFrom_node_support_pure S 4 rfl rfl (Finset.notMem_empty _) fun _ hy₁ => ?_
  simp only [S, ucGTypedPushSystem, gExecSystem, ucGSetupComp, bind_pure_comp,
    ProbComp.eval_map] at hy₁
  supp_cases hy₁ with ⟨⟨_, _⟩, _, rfl⟩
  rw [runFrom_succ_node_of_pure S 3 (i := .proto) rfl rfl (Finset.notMem_empty _)
    (out := .emit .globalQuery (g₂ _)) (by
      dsimp only [S, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
        Function.update]
      simp only [reduceCtorEq, ↓reduceDIte]
      rfl)]
  refine eval_runFrom_node_support_pure S 2 rfl rfl (Finset.notMem_empty _) fun _ hy₂ => ?_
  simp only [S, ucGTypedPushSystem, gExecSystem, ucGSetupComp, bind_pure_comp,
    ProbComp.eval_map] at hy₂
  supp_cases hy₂ with ⟨⟨_, _⟩, _, rfl⟩
  rw [runFrom_succ_node_of_pure S 1 (i := .proto) rfl rfl (Finset.notMem_empty _)
    (out := .emit .netReply (Sum.inl _)) (by
      dsimp only [S, ucGTypedPushSystem, gExecSystem, ucGProtoComp, SystemState.updateNode,
        Function.update]
      simp only [reduceCtorEq, ↓reduceDIte]
      rfl)]
  exact eval_runFrom_node_one_none S _ rfl rfl (Finset.notMem_empty _)

/-- When `run S₁` outputs `some true` and `run S₂` times out (`none`), their `exec` advantage is
exactly `1`. -/
theorem advantage_eq_one_of_pure_true_none {N₁ N₂ : Type} [DecidableEq N₁] [FinEnum N₁]
    [DecidableEq N₂] [FinEnum N₂] {e₁ e₂ : PortSig} {n₁ : N₁ → PortSig} {n₂ : N₂ → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {z₁ z₂ : List Bool} {f₁ f₂ : ℕ}
    (h₁ : (run S₁ z₁ f₁).eval = PMF.pure (some true))
    (h₂ : (run S₂ z₂ f₂).eval = PMF.pure none) :
    Game.advantage (exec S₁ z₁ f₁).eval (exec S₂ z₂ f₂).eval = 1 := by
  rw [eval_exec, h₁, eval_exec, h₂, PMF.pure_map, PMF.pure_map]
  simp [Game.advantage, Game.succProbability]

/-- Assemble the 6-conjunct asymmetric `(1, 1, tR)` vs. `(1, 1, tI)` probe fuel-sharpness theorem
on `gAdvPartyProbeEnv i x₀` (`tI < tR`) from the two maximal-timeout witnesses. -/
theorem probe_fuel_sharpness_of_none {n : ℕ} {In Out NQ₁ NR₁ NQ₂ NR₂ ιG : Type}
    {GSpec : ιG → Type} (G : UC.GlobalSetup GSpec)
    (π : UC.GlobalProtocol n In Out NQ₁ NR₁ GSpec)
    (φ : UC.GlobalProtocol n In Out NQ₂ NR₂ GSpec)
    {i : Fin n} (x₀ : In) (κ : ℕ) (z : List Bool) {tR tI fR fRm fI fIm fuel₁ fuel₂ : ℕ}
    (hlt : tI < tR) (hfR : ucGPullBridgeFuel 1 1 tR = fR) (hfRm : fR - 1 = fRm)
    (hfI : ucGPullBridgeFuel 1 1 tI = fI) (hfIm : fI - 1 = fIm)
    (hπ : (π κ {i}).IsExtQueryBounded tR) (hφ : (φ κ {i}).IsExtQueryBounded tI)
    (hRnone : (run (ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) {i}
      (gAdvPartyProbeEnv i x₀) κ) z fRm).eval = PMF.pure none)
    (hInone : (run (ucGTypedPushSystem G φ (UC.gDummyAdversary n _ _ _) {i}
      (gAdvPartyProbeEnv i x₀) κ) z fIm).eval = PMF.pure none)
    (hf₁ : fuel₁ < ucGPullBridgeFuel 1 1 tR) (hf₂ : fuel₂ < ucGPullBridgeFuel 1 1 tI) :
    let SR := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    let SI := ucGTypedPushSystem G φ (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
    (run SR z fuel₁).eval none = 1 ∧ (run SR z (ucGPullBridgeFuel 1 1 tR)).eval none = 0 ∧
      (run SI z fuel₂).eval none = 1 ∧ (run SI z (ucGPullBridgeFuel 1 1 tI)).eval none = 0 ∧
      Game.advantage (exec SR z fRm).eval (exec SI z fRm).eval = 1 ∧
      Game.advantage (exec SR z fR).eval (exec SI z fIm).eval = 1 := by
  subst hfR hfRm hfI hfIm
  dsimp only
  let SR := ucGTypedPushSystem G π (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
  let SI := ucGTypedPushSystem G φ (UC.gDummyAdversary n _ _ _) {i} (gAdvPartyProbeEnv i x₀) κ
  have hZ1 := extQueryBounded_of_total (gAdvPartyProbeEnv_isQueryBounded (Out := Out)
    (NetQ := NQ₁) (NetR := NR₁) (GSpec := GSpec) i x₀ κ z)
  have hZ2 := extQueryBounded_of_total (gAdvPartyProbeEnv_isQueryBounded (Out := Out)
    (NetQ := NQ₂) (NetR := NR₂) (GSpec := GSpec) i x₀ κ z)
  have hRfull : (run SR z (ucGPullBridgeFuel 1 1 tR)).eval = PMF.pure (some true) := by
    rw [eval_run_ucGTypedPushSystem G π _ {i} _ κ z hZ1
      (gDummyAdversary_isExtQueryBounded n _ _ GSpec κ {i}) hπ le_rfl,
      eval_gExec_map_true G π _ {i} _ κ z _ rfl, PMF.pure_map]
  have hImid : (run SI z (ucGPullBridgeFuel 1 1 tR - 1)).eval = PMF.pure (some true) := by
    rw [eval_run_ucGTypedPushSystem G φ _ {i} _ κ z hZ2
      (gDummyAdversary_isExtQueryBounded n _ _ GSpec κ {i}) hφ
      (by
        simp only [ucGPullBridgeFuel]
        omega),
      eval_gExec_map_true G φ _ {i} _ κ z _ rfl, PMF.pure_map]
  have hIfull := eval_run_ucGTypedPushSystem_none_eq_zero G φ _ {i} _ κ z hZ2
    (gDummyAdversary_isExtQueryBounded n _ _ GSpec κ {i}) hφ le_rfl
  refine ⟨by rw [eval_run_eq_pure_none_of_le SR z (by omega) hRnone, PMF.pure_apply_self],
    by
      rw [hRfull]
      simp,
    by rw [eval_run_eq_pure_none_of_le SI z (by omega) hInone, PMF.pure_apply_self],
    hIfull, (Game.advantage_comm _ _).trans (advantage_eq_one_of_pure_true_none hImid hRnone),
    advantage_eq_one_of_pure_true_none hRfull hInone⟩

end FuelSharpness

end Cslib.Crypto.Protocols.UC.TypedPush
