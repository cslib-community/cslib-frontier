/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic
public import CslibFrontier.Probability.IID

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Distance-Aware Random OT (`da-ROT`): `L_∞` Sum Composition and Modular Fuzzy PSI Compiler

Original formalization of additive sum composition (`L_∞` `da-ROT`) and the modular fuzzy PSI
compiler from any `DaROTProtocol`, motivated by Piske, Singh, Trieu, Kolesnikov, and Zikas
([PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025) and stacked on
`CslibFrontier.Crypto.Protocols.DistanceAwareOT.Basic` and `CslibFrontier.Probability.IID`:

1. **Additive sum composition and `L_∞` `da-ROT`** (`KeySplit`, `idealKeys_add`,
   `DaROTProtocol.prod`, `DaROTProtocol.trivial`, `DaROTProtocol.comap`,
   `DaROTProtocol.congrNear`, `LinfOutcome`, `LinfView`, `daROTLinfOf1D`, `daROT_Linf_keyS_succ`,
   `daROT_Linf_keyR_succ`, `daROT_Linf_correct`, `daROT_Linf_outOfRange_uniform`): summing the
   keys of independent 1D `da-ROT`s realizes the conjunction `∀ j, Near (x j) (y j)` while
   preserving both joint `(keyS, viewS)` receiver privacy and joint `(keyS, keyR, viewR)` receiver
   simulation; even a single far coordinate blinds the summed key pair to uniform `G × G`.
2. **Modular fuzzy PSI compiler** (`psiExec`, `psiOutput`, `psiSenderView`, `psiReceiverView`,
   `psiSimR`, `fuzzyPSI_of_daROT_correct`, `fuzzyPSI_of_daROT_receiver_private`,
   `fuzzyPSI_of_daROT_pairwisePattern_sim`, `fuzzyPSI_falsePositive_le`): running `nX * nY`
   independent `da-ROT` instances via `PMF.piFin` yields zero false negatives, exact joint
   `(keyS, viewS)` receiver privacy against a corrupt sender, exact receiver-view simulation from
   `ys` and the pairwise proximity pattern `Near (x_i, y_j)`, and false-positive probability at
   most `nX * nY / |G|`.

## Scope

* Original formalization motivated by [PiskeSinghTrieuKolesnikovZikas2025]; primary paper PDFs
  were not locally inspected for internal theorem or section locators.
* **Asymmetric semi-honest security**: inherits the asymmetric security model of `DaROTProtocol`
  (joint `(keyS, keyR, viewR)` receiver simulation paired with standalone `(keyS, viewS)`
  corrupt-sender input privacy, without decoupling `keyR` from `viewS` out of range). This
  suffices for one-way receiver-output fuzzy PSI (`psiExec`) where the sender learns no output.
* **Pairwise-pattern leakage in `fuzzyPSI_of_daROT_pairwisePattern_sim`**: direct pairwise key
  comparison (`psiReceiverView`) reveals which pairs `(i, j)` satisfy `Near (x_i, y_j)`, not only
  the union `{j | ∃ i, Near (x_i, y_j)}`. Hiding the matching sender index `i` via shuffling /
  OPRF / oblivious-OR remains open under `#14000`.

## Main definitions

* `Cslib.Crypto.Protocols.DistanceAwareOT.KeySplit`: summed key pair together with the first
  component's receiver key.
* `Cslib.Crypto.Protocols.DistanceAwareOT.DaROTProtocol.prod`, `.trivial`, `.comap`, `.congrNear`:
  protocol combinators for sum composition and reindexing.
* `Cslib.Crypto.Protocols.DistanceAwareOT.LinfOutcome`, `.LinfView`, `.daROTLinfOf1D`: `d`-fold
  sum composition realizing `L_∞` proximity.
* `Cslib.Crypto.Protocols.DistanceAwareOT.psiExec`, `.psiOutput`, `.psiSenderView`,
  `.psiReceiverView`, `.psiSimR`: modular fuzzy PSI compiler over `PMF.piFin`.

## Main results

* `Cslib.Crypto.Protocols.DistanceAwareOT.idealKeys_add`, `.daROT_Linf_keyS_succ`,
  `.daROT_Linf_keyR_succ`, `.daROT_Linf_correct`, `.daROT_Linf_outOfRange_uniform`: key-sum lemma,
  coordinate-sum specification, and `L_∞` correctness and blinding.
* `Cslib.Crypto.Protocols.DistanceAwareOT.fuzzyPSI_of_daROT_correct`,
  `.fuzzyPSI_of_daROT_receiver_private`, `.fuzzyPSI_of_daROT_pairwisePattern_sim`,
  `.fuzzyPSI_falsePositive_le`: fuzzy PSI zero false negatives, exact `(keyS, viewS)` receiver
  privacy, pairwise-pattern receiver-view simulation, and `nX * nY / |G|` false-positive bound.

## References

Background reference (primary paper PDF was not locally inspected for internal theorem or section
locators):

* [L. Piske, J. Singh, N. Trieu, V. Kolesnikov, and V. Zikas, *Distance-Aware OT with Application
  to Fuzzy PSI*][PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025, pp. 4679–4691.
-/

public section

namespace Cslib.Crypto.Protocols.DistanceAwareOT

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal

/-! ### 1. Additive Sum Composition and `L_∞` `da-ROT` -/

/-- Summed key pair `(keyS, keyR)` together with the first component's receiver key `firstR`,
used to state the key-sum lemma without nested tuple projections. -/
structure KeySplit (G : Type) where
  /-- Summed sender key `k_{S,1} + k_{S,2}`. -/
  keyS : G
  /-- Summed receiver key `k_{R,1} + k_{R,2}`. -/
  keyR : G
  /-- First component's receiver key `k_{R,1}`. -/
  firstR : G

section Compose

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G]

omit [AddCommGroup G] in
private theorem idealKeys_eq_map (b : Bool) :
    idealKeys G b = (PMF.uniformOfFintype (G × G)).map fun p => (p.1, if b then p.1 else p.2) := by
  rw [idealKeys, ← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

private theorem uniform_map_eq_of_fst_equiv {α β γ δ : Type} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] [Finite γ] [Nonempty γ] (e : α ≃ β × γ) (f : β → δ) (g : α → δ)
    (h : ∀ a, g a = f (e a).1) :
    (PMF.uniformOfFintype α).map g = (PMF.uniformOfFintype β).map f := by
  let : Fintype γ := Fintype.ofFinite γ
  rw [show g = fun a => f (e a).1 from funext h,
    ← PMF.uniformOfFintype_prod_map_fst (α := β) (β := γ), PMF.map_comp,
    ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

private def keySumEquivFF : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, u₁ + u₂), u₁), k₁)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((d, c), (a - d, b - c))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

private def keySumEquivFT : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, u₁ + k₂), u₁), u₂)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((a - (b - c), c), (b - c, d))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

private def keySumEquivTF : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, k₁ + u₂), k₁), u₁)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((c, d), (a - c, b - c))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

private def keySumEquivTT : (G × G) × (G × G) ≃ ((G × G) × G) × G where
  toFun := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => (((k₁ + k₂, u₁), k₁), u₂)
  invFun := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ((c, b), (a - c, d))
  left_inv := fun ⟨⟨k₁, u₁⟩, ⟨k₂, u₂⟩⟩ => by simp
  right_inv := fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => by simp

/-- **Key-sum lemma**: summing two independent ideal key pairs gives the ideal key pair for the
conjunction `b₁ && b₂`, and the first receiver key is an independent uniform split of the sum. -/
theorem idealKeys_add (b₁ b₂ : Bool) :
    ((idealKeys G b₁).bind fun p =>
        (idealKeys G b₂).map fun q => (⟨p.1 + q.1, p.2 + q.2, p.2⟩ : KeySplit G)) =
      (idealKeys G (b₁ && b₂)).bind fun p =>
        (PMF.uniformOfFintype G).map fun k => (⟨p.1, p.2, k⟩ : KeySplit G) := by
  rw [idealKeys_eq_map, idealKeys_eq_map, idealKeys_eq_map, PMF.bind_map, PMF.bind_map]
  simp only [Function.comp_def, PMF.map_comp, PMF.uniformOfFintype_bind_map]
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.and_true]
  · exact uniform_map_eq_of_fst_equiv (keySumEquivFF (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  · exact uniform_map_eq_of_fst_equiv (keySumEquivFT (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  · exact uniform_map_eq_of_fst_equiv (keySumEquivTF (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  · exact uniform_map_eq_of_fst_equiv (keySumEquivTT (G := G)) _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

end Compose

namespace DaROTProtocol

section Prod

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G]
  {X₁ Y₁ X₂ Y₂ Ω₁ Ω₂ VS₁ VS₂ VR₁ VR₂ : Type} {N₁ : X₁ → Y₁ → Prop} {N₂ : X₂ → Y₂ → Prop}
  [DecidableRel N₁] [DecidableRel N₂]
  (P₁ : DaROTProtocol X₁ Y₁ N₁ G Ω₁ VS₁ VR₁) (P₂ : DaROTProtocol X₂ Y₂ N₂ G Ω₂ VS₂ VR₂)

private noncomputable def prodSimR (y : Y₁ × Y₂) (K : G) : PMF (VR₁ × VR₂) :=
  (PMF.uniformOfFintype G).bind fun k =>
    (P₁.simR y.1 k).bind fun v₁ => (P₂.simR y.2 (K - k)).map fun v₂ => (v₁, v₂)

private theorem prod_joint_eq (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
        fun ω => (⟨P₁.keyS ω.1 + P₂.keyS ω.2, P₁.keyR ω.1 + P₂.keyR ω.2,
          (P₁.viewR ω.1, P₂.viewR ω.2)⟩ : ReceiverJoint G (VR₁ × VR₂))) =
      ((P₁.exec x.1 y.1).map fun ω =>
          (⟨P₁.keyS ω, P₁.keyR ω, P₁.viewR ω⟩ : ReceiverJoint G VR₁)).bind fun t₁ =>
        ((P₂.exec x.2 y.2).map fun ω =>
            (⟨P₂.keyS ω, P₂.keyR ω, P₂.viewR ω⟩ : ReceiverJoint G VR₂)).map fun t₂ =>
          ⟨t₁.keyS + t₂.keyS, t₁.keyR + t₂.keyR, (t₁.viewR, t₂.viewR)⟩ := by
  simp only [pmf_norm, Function.comp_def]

private theorem prod_receiver_sim (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
        fun ω => (⟨P₁.keyS ω.1 + P₂.keyS ω.2, P₁.keyR ω.1 + P₂.keyR ω.2,
          (P₁.viewR ω.1, P₂.viewR ω.2)⟩ : ReceiverJoint G (VR₁ × VR₂))) =
      (idealKeys G (decide (N₁ x.1 y.1 ∧ N₂ x.2 y.2))).bind fun p =>
        (prodSimR P₁ P₂ y p.2).map fun v => ⟨p.1, p.2, v⟩ := by
  rw [prod_joint_eq, P₁.receiver_sim, P₂.receiver_sim, Bool.decide_and]
  set H : KeySplit G → PMF (ReceiverJoint G (VR₁ × VR₂)) := fun t =>
    (P₁.simR y.1 t.firstR).bind fun v₁ => (P₂.simR y.2 (t.keyR - t.firstR)).map fun v₂ =>
      ⟨t.keyS, t.keyR, (v₁, v₂)⟩ with hH
  have hR : ((idealKeys G (decide (N₁ x.1 y.1) && decide (N₂ x.2 y.2))).bind fun p =>
      (prodSimR P₁ P₂ y p.2).map fun v => (⟨p.1, p.2, v⟩ : ReceiverJoint G (VR₁ × VR₂))) =
      ((idealKeys G (decide (N₁ x.1 y.1) && decide (N₂ x.2 y.2))).bind fun p =>
        (PMF.uniformOfFintype G).map fun k => (⟨p.1, p.2, k⟩ : KeySplit G)).bind H := by
    simp only [prodSimR, hH, pmf_norm, Function.comp_def]
  rw [hR, ← idealKeys_add]
  simp only [hH, pmf_norm, Function.comp_def, add_sub_cancel_left]
  pmf_swap

/-- **Sum composition of two `da-ROT`s**: running two independent `da-ROT`s and summing the keys
gives a `da-ROT` for the conjunction of the proximity relations. -/
noncomputable def prod :
    DaROTProtocol (X₁ × X₂) (Y₁ × Y₂) (fun x y => N₁ x.1 y.1 ∧ N₂ x.2 y.2) G (Ω₁ × Ω₂)
      (VS₁ × VS₂) (VR₁ × VR₂) where
  exec x y := (P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)
  keyS ω := P₁.keyS ω.1 + P₂.keyS ω.2
  keyR ω := P₁.keyR ω.1 + P₂.keyR ω.2
  viewS ω := (P₁.viewS ω.1, P₂.viewS ω.2)
  viewR ω := (P₁.viewR ω.1, P₂.viewR ω.2)
  simR := prodSimR P₁ P₂
  receiver_private x y y' := by
    have h (y : Y₁ × Y₂) :
        (((P₁.exec x.1 y.1).bind fun ω₁ => (P₂.exec x.2 y.2).map fun ω₂ => (ω₁, ω₂)).map
            fun ω => (P₁.keyS ω.1 + P₂.keyS ω.2, (P₁.viewS ω.1, P₂.viewS ω.2))) =
          (((P₁.exec x.1 y.1).map fun ω => (P₁.keyS ω, P₁.viewS ω)).bind fun a =>
            ((P₂.exec x.2 y.2).map fun ω => (P₂.keyS ω, P₂.viewS ω)).map fun b =>
              (a.1 + b.1, (a.2, b.2))) := by
      simp only [pmf_norm, Function.comp_def]
    rw [h y, h y', P₁.receiver_private x.1 y.1 y'.1, P₂.receiver_private x.2 y.2 y'.2]
  receiver_sim := prod_receiver_sim P₁ P₂

end Prod

section Reindex

variable {G : Type} [Fintype G] [Nonempty G] {X Y : Type} {Near : X → Y → Prop}
  [DecidableRel Near] {Ω VS VR : Type}

/-- The always-near `da-ROT` (both parties receive the same uniform key); unit of sum composition.
-/
noncomputable def trivial (X Y : Type) (G : Type) [Fintype G] [Nonempty G] :
    DaROTProtocol X Y (fun _ _ => True) G G Unit Unit where
  exec _ _ := PMF.uniformOfFintype G
  keyS k := k
  keyR k := k
  viewS _ := ()
  viewR _ := ()
  simR _ _ := PMF.pure ()
  receiver_private _ _ _ := rfl
  receiver_sim _ _ := by
    simp only [decide_true, idealKeys, ↓reduceIte, PMF.pure_map, pmf_norm, PMF.bind_const]
    exact (PMF.bind_pure_comp _ _).symm

/-- Reindex a `da-ROT` along input maps. -/
def comap (P : DaROTProtocol X Y Near G Ω VS VR) {X' Y' : Type} (f : X' → X) (g : Y' → Y) :
    DaROTProtocol X' Y' (fun x y => Near (f x) (g y)) G Ω VS VR where
  exec x y := P.exec (f x) (g y)
  keyS := P.keyS
  keyR := P.keyR
  viewS := P.viewS
  viewR := P.viewR
  simR y := P.simR (g y)
  receiver_private x y y' := P.receiver_private (f x) (g y) (g y')
  receiver_sim x y := P.receiver_sim (f x) (g y)

/-- Replace the proximity relation by a pointwise equivalent one. -/
def congrNear (P : DaROTProtocol X Y Near G Ω VS VR) {Near' : X → Y → Prop} [DecidableRel Near']
    (h : ∀ x y, Near x y ↔ Near' x y) : DaROTProtocol X Y Near' G Ω VS VR where
  exec := P.exec
  keyS := P.keyS
  keyR := P.keyR
  viewS := P.viewS
  viewR := P.viewR
  simR := P.simR
  receiver_private := P.receiver_private
  receiver_sim x y := by rw [P.receiver_sim x y, decide_eq_decide.mpr (h x y)]

end Reindex

end DaROTProtocol

section Linf

variable {G : Type} [Fintype G] [Nonempty G] [AddCommGroup G] {X Y : Type}
  {Near : X → Y → Prop} [DecidableRel Near] {Ω VS VR : Type}

/-- Execution outcomes of the `d`-fold sum composition. -/
@[expose] def LinfOutcome (G Ω : Type) : ℕ → Type
  | 0 => G
  | d + 1 => Ω × LinfOutcome G Ω d

/-- Views of the `d`-fold sum composition. -/
@[expose] def LinfView (V : Type) : ℕ → Type
  | 0 => Unit
  | d + 1 => V × LinfView V d

/-- **`L_∞` `da-ROT` from 1D `da-ROT` via key summation**: runs `d` independent copies of `P` and
sums the sender and receiver keys, realizing `∀ j, Near (x j) (y j)`. -/
noncomputable def daROTLinfOf1D (P : DaROTProtocol X Y Near G Ω VS VR) :
    (d : ℕ) → DaROTProtocol (Fin d → X) (Fin d → Y) (fun x y => ∀ j, Near (x j) (y j)) G
      (LinfOutcome G Ω d) (LinfView VS d) (LinfView VR d)
  | 0 => (DaROTProtocol.trivial (Fin 0 → X) (Fin 0 → Y) G).congrNear fun _ _ => by simp
  | d + 1 => ((P.prod (daROTLinfOf1D P d)).comap (fun x : Fin (d + 1) → X => (x 0, Fin.tail x))
      (fun y : Fin (d + 1) → Y => (y 0, Fin.tail y))).congrNear fun x y => by
        simp only [Fin.forall_fin_succ, Fin.tail]

/-- The `L_∞` sender key is the sum of the coordinate keys. -/
theorem daROT_Linf_keyS_succ (P : DaROTProtocol X Y Near G Ω VS VR) (d : ℕ)
    (ω : Ω × LinfOutcome G Ω d) :
    (daROTLinfOf1D P (d + 1)).keyS ω = P.keyS ω.1 + (daROTLinfOf1D P d).keyS ω.2 := by
  rfl

/-- The `L_∞` receiver key is the sum of the coordinate keys. -/
theorem daROT_Linf_keyR_succ (P : DaROTProtocol X Y Near G Ω VS VR) (d : ℕ)
    (ω : Ω × LinfOutcome G Ω d) :
    (daROTLinfOf1D P (d + 1)).keyR ω = P.keyR ω.1 + (daROTLinfOf1D P d).keyR ω.2 := by
  rfl

/-- **`L_∞` correctness**: if every coordinate is near, the summed keys agree. -/
theorem daROT_Linf_correct (P : DaROTProtocol X Y Near G Ω VS VR) {d : ℕ} {x : Fin d → X}
    {y : Fin d → Y} (h : ∀ j, Near (x j) (y j)) {ω : LinfOutcome G Ω d}
    (hω : ω ∈ ((daROTLinfOf1D P d).exec x y).support) :
    (daROTLinfOf1D P d).keyR ω = (daROTLinfOf1D P d).keyS ω :=
  (daROTLinfOf1D P d).daROT_correct h hω

/-- **`L_∞` blinding**: if even one coordinate is far, the summed key pair is uniform on `G × G`.
-/
theorem daROT_Linf_outOfRange_uniform (P : DaROTProtocol X Y Near G Ω VS VR) {d : ℕ}
    {x : Fin d → X} {y : Fin d → Y} (h : ∃ j, ¬ Near (x j) (y j)) :
    ((daROTLinfOf1D P d).exec x y).map
        (fun ω => ((daROTLinfOf1D P d).keyS ω, (daROTLinfOf1D P d).keyR ω)) =
      PMF.uniformOfFintype (G × G) :=
  (daROTLinfOf1D P d).daROT_outOfRange_uniform fun hall =>
    let ⟨j, hj⟩ := h
    hj (hall j)

end Linf

/-! ### 2. Modular Fuzzy PSI Compiler -/

section PSI

variable {X Y : Type} {Near : X → Y → Prop} [DecidableRel Near] {G : Type} [Fintype G]
  [Nonempty G] {Ω VS VR : Type} (P : DaROTProtocol X Y Near G Ω VS VR) {nX nY : ℕ}

/-- Fuzzy PSI execution: one independent `da-ROT` per pair `(x_i, y_j)` via `PMF.piFin`. -/
noncomputable def psiExec (xs : Fin nX → X) (ys : Fin nY → Y) : PMF (Fin nX → Fin nY → Ω) :=
  PMF.piFin fun i => PMF.piFin fun j => P.exec (xs i) (ys j)

/-- Receiver's fuzzy PSI output: indices `j` whose key matches the sender's key for some `i`. -/
noncomputable def psiOutput [DecidableEq G] (ω : Fin nX → Fin nY → Ω) : Finset (Fin nY) :=
  Finset.univ.filter fun j => ∃ i, P.keyR (ω i j) = P.keyS (ω i j)

/-- Sender's fuzzy PSI view: its `da-ROT` keys and views `(keyS, viewS)` across all `(i, j)`. -/
@[expose] def psiSenderView (ω : Fin nX → Fin nY → Ω) : Fin nX → Fin nY → G × VS :=
  fun i j => (P.keyS (ω i j), P.viewS (ω i j))

/-- Receiver's fuzzy PSI view: sender keys sent in the clear paired with receiver keys and views. -/
@[expose] def psiReceiverView (ω : Fin nX → Fin nY → Ω) :
    Fin nX → Fin nY → ReceiverJoint G VR :=
  fun i j => ⟨P.keyS (ω i j), P.keyR (ω i j), P.viewR (ω i j)⟩

/-- Receiver-view simulator taking receiver inputs `ys` and the pairwise proximity pattern `b`. -/
noncomputable def psiSimR (ys : Fin nY → Y) (b : Fin nX → Fin nY → Bool) :
    PMF (Fin nX → Fin nY → ReceiverJoint G VR) :=
  PMF.piFin fun i => PMF.piFin fun j =>
    (idealKeys G (b i j)).bind fun q => (P.simR (ys j) q.2).map fun v => ⟨q.1, q.2, v⟩

private theorem psiExec_map_eval (xs : Fin nX → X) (ys : Fin nY → Y) (i : Fin nX) (j : Fin nY) :
    (psiExec P xs ys).map (fun ω => ω i j) = P.exec (xs i) (ys j) := by
  rw [show (fun ω : Fin nX → Fin nY → Ω => ω i j) = (fun r => r j) ∘ (fun ω => ω i) from rfl,
    ← PMF.map_comp, psiExec, PMF.piFin_map_eval, PMF.piFin_map_eval]

/-- **Zero false negatives**: every `y_j` near some `x_i` is included in `psiOutput`. -/
theorem fuzzyPSI_of_daROT_correct [DecidableEq G] {xs : Fin nX → X} {ys : Fin nY → Y}
    {ω : Fin nX → Fin nY → Ω} (hω : ω ∈ (psiExec P xs ys).support) {i : Fin nX} {j : Fin nY}
    (h : Near (xs i) (ys j)) : j ∈ psiOutput P ω := by
  simp only [psiOutput, Finset.mem_filter, Finset.mem_univ, true_and]
  have hij := (PMF.mem_support_piFin_iff _ _).mp ((PMF.mem_support_piFin_iff _ _).mp hω i) j
  exact ⟨i, P.daROT_correct h hij⟩

/-- **Exact receiver privacy**: the sender's joint key-and-view matrix `psiSenderView` has the
same law for all receiver sets (standalone corrupt-sender input privacy for one-way PSI). -/
theorem fuzzyPSI_of_daROT_receiver_private (xs : Fin nX → X) (ys ys' : Fin nY → Y) :
    (psiExec P xs ys).map (psiSenderView P) = (psiExec P xs ys').map (psiSenderView P) := by
  have h (ys : Fin nY → Y) : (psiExec P xs ys).map (psiSenderView P) =
      PMF.piFin fun i => PMF.piFin fun j =>
        (P.exec (xs i) (ys j)).map fun ω => (P.keyS ω, P.viewS ω) := by
    simp only [psiExec, PMF.piFin_map]
    rfl
  rw [h, h]
  exact congrArg PMF.piFin (funext fun i =>
    congrArg PMF.piFin (funext fun j => P.receiver_private _ _ _))

/-- **Exact pairwise-pattern receiver-view simulation**: the receiver's entire view
`psiReceiverView` is simulated exactly from `ys` and the pairwise proximity matrix
`fun i j => decide (Near (xs i) (ys j))` (direct pairwise comparison reveals which sender index `i`
matched `j`; hiding `i` requires an additional shuffling/OPRF/oblivious-OR layer). -/
theorem fuzzyPSI_of_daROT_pairwisePattern_sim (xs : Fin nX → X) (ys : Fin nY → Y) :
    (psiExec P xs ys).map (psiReceiverView P) =
      psiSimR P ys fun i j => decide (Near (xs i) (ys j)) := by
  simp only [psiExec, psiSimR, ← P.receiver_sim, PMF.piFin_map]
  rfl

private theorem uniform_pair_diag :
    (PMF.uniformOfFintype (G × G)).toOuterMeasure {p | p.1 = p.2} = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter (· ∈ {p : G × G | p.1 = p.2})).card = Fintype.card G := by
    rw [show Fintype.card G = (Finset.univ : Finset G).diag.card by simp]
    congr 1
    ext p
    simp [Finset.mem_diag]
  have h0 : (Fintype.card G : ℝ≥0∞) ≠ 0 := by simp
  have ht : (Fintype.card G : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcard, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht),
    ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **False-positive bound**: the probability that any far pair `(x_i, y_j)` produces colliding
keys is at most `nX * nY / |G|`. -/
theorem fuzzyPSI_falsePositive_le (xs : Fin nX → X) (ys : Fin nY → Y) :
    (psiExec P xs ys).toOuterMeasure
        {ω | ∃ i j, ¬ Near (xs i) (ys j) ∧ P.keyS (ω i j) = P.keyR (ω i j)} ≤
      (nX * nY : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ := by
  have hsub : {ω : Fin nX → Fin nY → Ω | ∃ i j, ¬ Near (xs i) (ys j) ∧
      P.keyS (ω i j) = P.keyR (ω i j)} ⊆ ⋃ ij : Fin nX × Fin nY,
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} := by
    rintro ω ⟨i, j, h⟩
    exact Set.mem_iUnion.mpr ⟨(i, j), h⟩
  have hterm : ∀ ij : Fin nX × Fin nY, (psiExec P xs ys).toOuterMeasure
      {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} ≤
        (Fintype.card G : ℝ≥0∞)⁻¹ := by
    rintro ⟨i, j⟩
    by_cases hn : Near (xs i) (ys j)
    · simp [hn]
    · have hset : {ω : Fin nX → Fin nY → Ω | ¬ Near (xs i) (ys j) ∧
          P.keyS (ω i j) = P.keyR (ω i j)} =
          (fun ω => (P.keyS (ω i j), P.keyR (ω i j))) ⁻¹' {p | p.1 = p.2} := by
        ext ω
        simp [hn]
      have hmap : (psiExec P xs ys).map (fun ω => (P.keyS (ω i j), P.keyR (ω i j))) =
          (P.exec (xs i) (ys j)).map fun ω => (P.keyS ω, P.keyR ω) := by
        rw [← psiExec_map_eval P xs ys i j, PMF.map_comp]
        rfl
      rw [hset, ← PMF.toOuterMeasure_map_apply, hmap, P.daROT_outOfRange_uniform hn,
        uniform_pair_diag]
  calc _ ≤ (psiExec P xs ys).toOuterMeasure (⋃ ij : Fin nX × Fin nY,
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ ij : Fin nX × Fin nY, (psiExec P xs ys).toOuterMeasure
        {ω | ¬ Near (xs ij.1) (ys ij.2) ∧ P.keyS (ω ij.1 ij.2) = P.keyR (ω ij.1 ij.2)} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ij : Fin nX × Fin nY, (Fintype.card G : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun ij _ => hterm ij
    _ = _ := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

end PSI

/-! ### 3. Concrete Non-Vacuity Witness -/

/- Concrete witness on 2D `L_∞` (`δ = 2`, `G = ZMod 17`) built from `daROT1DOfBatchOT`: verifies
near match `(1, 1)` vs `(0, 0)`, single-coordinate far blinding `(0, 5)` vs `(0, 0)`, exact
fuzzy PSI near inclusion at `x = ![1, 5]`, `y = ![0, 7]`, and the false-positive bound
`4 / 17 < 1` for `nX = nY = 2`. -/
private example :
    let P1D := daROT1DOfBatchOT (ZMod 17) (fun (x : ℕ) (t : Fin 8) => NatNear 2 x t)
    (∀ ω ∈ ((daROTLinfOf1D P1D 2).exec ![1, 1] ![0, 0]).support,
      (daROTLinfOf1D P1D 2).keyR ω = (daROTLinfOf1D P1D 2).keyS ω) ∧
    (((daROTLinfOf1D P1D 2).exec ![0, 5] ![0, 0]).map
        (fun ω => ((daROTLinfOf1D P1D 2).keyS ω, (daROTLinfOf1D P1D 2).keyR ω)) =
      PMF.uniformOfFintype (ZMod 17 × ZMod 17)) ∧
    (∀ ω ∈ (psiExec P1D ![1, 5] ![0, 7]).support, 0 ∈ psiOutput P1D ω) ∧
    (∀ (xs : Fin 2 → ℕ) (ys : Fin 2 → Fin 8),
      (psiExec P1D xs ys).toOuterMeasure
          {ω | ∃ i j, ¬ NatNear 2 (xs i) (ys j) ∧
            P1D.keyS (ω i j) = P1D.keyR (ω i j)} < 1) := by
  intro P1D
  refine ⟨fun ω hω => daROT_Linf_correct _ (by decide) hω,
    daROT_Linf_outOfRange_uniform _ ⟨1, by decide⟩,
    fun ω hω => fuzzyPSI_of_daROT_correct P1D hω (i := 0) (j := 0) (by decide),
    fun xs ys => ?_⟩
  refine (fuzzyPSI_falsePositive_le P1D xs ys).trans_lt ?_
  rw [ZMod.card, ← div_eq_mul_inv, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

end Cslib.Crypto.Protocols.DistanceAwareOT
