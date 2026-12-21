/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Crypto.Protocols.MPC.BatchOT
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Distance-Aware Random Oblivious Transfer (`da-ROT`): Geometry, Interface, Batched-OT, and `L_p`

Original formalization of modular distance-aware random oblivious transfer (`da-ROT`) foundations
motivated by Piske, Singh, Trieu, Kolesnikov, and Zikas ([PiskeSinghTrieuKolesnikovZikas2025],
ACM CCS 2025):

1. **Distances, wraparound, and clamped intervals** (`NatNear`, `ModBand`, `modBand_iff_natNear`,
   `modBand_false_match_of_lt`, `mem_clampedInterval_iff`, `shiftedWindow_iff_natNear`,
   `cyclicWindow_iff`): the modular band test `(x - y) mod 2^w ∈ [0, δ] ∪ [2^w - δ, 2^w - 1]` is
   exact for inputs `< B` under the padding guard `B + δ ≤ 2 ^ w`, and suffers a wraparound false
   match at `x = 0`, `y = 2 ^ w - δ` whenever `2 ^ w < B + δ` and `2 * δ < 2 ^ w`.
2. **Asymmetric semi-honest `da-ROT` interface** (`idealKeys`, `ReceiverJoint`, `DaROTProtocol`,
   `daROT_keys`, `daROT_correct`, `daROT_outOfRange_uniform`, `daROT_sender_private`, `daROTIdeal`):
   one unified execution law `exec x y` outputs sender key `keyS`, receiver key `keyR`, and both
   parties' views; `receiver_private` requires the sender's joint output-and-view `(keyS, viewS)`
   to be independent of `y`, and `receiver_sim` requires `(keyS, keyR, viewR)` to match `idealKeys`
   paired with a simulator seeing only `(y, keyR)`.
3. **Information-theoretic 1D `da-ROT` in the ideal batched-OT hybrid** (`BOTCoins`, `BOTOutcome`,
   `daROT1DOfBatchOT`): prepares `m_t = k_S` when `Near x t` and fresh uniform `u_t` otherwise,
   transferred via an internal prefix-sum 1-out-of-`N` reduction to `N` ideal 1-out-of-2 transfers
   (`Cslib.Crypto.Protocols.MPC.batchOTAnswer`).
4. **`L_p` `da-ROT` in the ideal additive-sharing hybrid** (`lpPowDist`, `LpNear`, `ShareNear`,
   `lpShare`, `shareNear_iff_lpNear`, `LpOutcome`, `daROTLpOfAdditive`): ideal additive sharing of
   `∑_j |x_j - y_j| ^ p` under the no-wrap guard `d * D ^ p < M`, followed by one threshold
   `da-ROT` on the shares, realizes `L_p` proximity.

## Scope

* Original formalization motivated by [PiskeSinghTrieuKolesnikovZikas2025]; primary paper PDFs
  were not locally inspected for internal theorem or section locators.
* **Asymmetric semi-honest security boundary**: `DaROTProtocol` captures exact joint
  `(keyS, keyR, viewR)` simulation security against a corrupt receiver (`receiver_sim`) paired with
  exact standalone `(keyS, viewS)` input privacy against a corrupt sender (`receiver_private`,
  without decoupling `keyR` from `viewS` out of range — for example, in `daROT1DOfBatchOT` the
  out-of-range key `keyR = ω.coins.pads c` is determined by `viewS = ω.coins` and `c`). This
  matches one-way receiver-output fuzzy PSI, not arbitrary reactive composition where the sender
  observes values derived from `keyR`.
* `daROT1DOfBatchOT` and `daROTLpOfAdditive` work in the ideal batched-OT hybrid and ideal
  additive-sharing hybrid respectively. `L_∞` sum composition, the modular fuzzy PSI compiler, and
  the preprocessing DIF-based 1D `da-ROT` land in `CslibFrontier.Crypto.Protocols.DistanceAwareOT`.

## Main definitions

* `Cslib.Crypto.Protocols.DistanceAwareOT.NatNear`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.ModBand`: `ℕ` proximity `|x - y| ≤ δ` and modular band
  test in `ZMod (2 ^ w)`.
* `Cslib.Crypto.Protocols.DistanceAwareOT.idealKeys`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.ReceiverJoint`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.DaROTProtocol`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.daROTIdeal`: ideal `da-ROT` key law and simulation-based
  protocol interface.
* `Cslib.Crypto.Protocols.DistanceAwareOT.BOTCoins`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.BOTOutcome`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.daROT1DOfBatchOT`: ideal batched-OT hybrid 1D `da-ROT`.
* `Cslib.Crypto.Protocols.DistanceAwareOT.lpPowDist`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.LpNear`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.ShareNear`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.LpOutcome`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.daROTLpOfAdditive`: additive-share `L_p` `da-ROT`.

## Main results

* `Cslib.Crypto.Protocols.DistanceAwareOT.modBand_iff_natNear`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.modBand_false_match_of_lt`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.mem_clampedInterval_iff`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.shiftedWindow_iff_natNear`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.cyclicWindow_iff`: exactness of the `B + δ ≤ 2 ^ w`
  padding guard, wraparound false-match counterexample, and cyclic/clamped interval equivalences.
* `Cslib.Crypto.Protocols.DistanceAwareOT.DaROTProtocol.daROT_keys`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.DaROTProtocol.daROT_correct`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.DaROTProtocol.daROT_outOfRange_uniform`,
  `Cslib.Crypto.Protocols.DistanceAwareOT.DaROTProtocol.daROT_sender_private`: key law, exact
  near correctness, out-of-range uniformity, and marginal `(keyR, viewR)` sender privacy.
* `Cslib.Crypto.Protocols.DistanceAwareOT.shareNear_iff_lpNear`: `L_p` additive-share no-wrap
  guard.

## References

Background reference (primary paper PDF was not locally inspected for internal theorem or section
locators):

* [L. Piske, J. Singh, N. Trieu, V. Kolesnikov, and V. Zikas, *Distance-Aware OT with Application
  to Fuzzy PSI*][PiskeSinghTrieuKolesnikovZikas2025], ACM CCS 2025.
-/

public section

namespace Cslib.Crypto.Protocols.DistanceAwareOT

open Cslib Cslib.Crypto Cslib.Probability

/-! ### 1. Distances, Modular Wraparound, and Clamped Intervals -/

/-- `|x - y| ≤ δ` on `ℕ`, written without truncated subtraction. -/
@[expose] def NatNear (δ x y : ℕ) : Prop :=
  x ≤ y + δ ∧ y ≤ x + δ

instance (δ : ℕ) : DecidableRel (NatNear δ) := fun x y =>
  inferInstanceAs (Decidable (x ≤ y + δ ∧ y ≤ x + δ))

/-- Characterization of `NatNear δ x y` via integer absolute difference. -/
theorem natNear_iff_natAbs (δ x y : ℕ) : NatNear δ x y ↔ ((x : ℤ) - y).natAbs ≤ δ := by
  unfold NatNear
  omega

/-- Symmetry of `NatNear`. -/
theorem natNear_comm (δ x y : ℕ) : NatNear δ x y ↔ NatNear δ y x := by
  unfold NatNear
  omega

private theorem val_natCast_sub_natCast {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a : ZMod n) - b).val = if b ≤ a then a - b else n + a - b := by
  split_ifs with h
  · rw [← Nat.cast_sub h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · have e : (a : ZMod n) - b = ((n + a - b : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- Modular band test `(x - y) mod 2^w ∈ [0, δ] ∪ [2^w - δ, 2^w - 1]` in `ZMod (2 ^ w)`. -/
@[expose] def ModBand (w δ x y : ℕ) : Prop :=
  ((x : ZMod (2 ^ w)) - y).val ≤ δ ∨ 2 ^ w - δ ≤ ((x : ZMod (2 ^ w)) - y).val

instance (w δ : ℕ) : DecidableRel (ModBand w δ) := fun x y =>
  inferInstanceAs (Decidable (((x : ZMod (2 ^ w)) - y).val ≤ δ ∨
    2 ^ w - δ ≤ ((x : ZMod (2 ^ w)) - y).val))

/-- **Exact modular band test under padding**: if `x, y < B` and `B + δ ≤ 2 ^ w`, then
`ModBand w δ x y ↔ NatNear δ x y`. -/
theorem modBand_iff_natNear {w δ B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B) (hy : y < B) :
    ModBand w δ x y ↔ NatNear δ x y := by
  rw [ModBand, val_natCast_sub_natCast (by omega) (by omega)]
  unfold NatNear
  split_ifs <;> omega

/-- **Wraparound false match**: whenever `2 ^ w < B + δ` and `2 * δ < 2 ^ w`, `ModBand w δ`
falsely accepts the far pair `x = 0`, `y = 2 ^ w - δ`. -/
theorem modBand_false_match_of_lt {w δ B : ℕ} (hB : 2 ^ w < B + δ) (hδ : 2 * δ < 2 ^ w) :
    ∃ x y, x < B ∧ y < B ∧ ModBand w δ x y ∧ ¬ NatNear δ x y := by
  refine ⟨0, 2 ^ w - δ, by omega, by omega, Or.inl ?_, ?_⟩
  · have e : ((0 : ℕ) : ZMod (2 ^ w)) - ((2 ^ w - δ : ℕ) : ZMod (2 ^ w)) = (δ : ZMod (2 ^ w)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      simp
    rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · unfold NatNear
    omega

/-- **Exact clamped unsigned interval**: for `t < 2 ^ w`, membership in
`[y - δ, min (2 ^ w - 1) (y + δ)]` (with truncated `ℕ` subtraction) is equivalent to
`NatNear δ t y`. -/
theorem mem_clampedInterval_iff {w δ y t : ℕ} (ht : t < 2 ^ w) :
    (y - δ ≤ t ∧ t ≤ min (2 ^ w - 1) (y + δ)) ↔ NatNear δ t y := by
  unfold NatNear
  constructor <;> intro h <;> omega

/-- **Shifted window test** used by the DIF construction: under `B + δ ≤ 2 ^ w` and `x, y < B`,
`((y - x + δ) mod 2^w) ≤ 2 * δ ↔ NatNear δ x y`. -/
theorem shiftedWindow_iff_natNear {w δ B x y : ℕ} (hB : B + δ ≤ 2 ^ w) (hx : x < B) (hy : y < B) :
    ((y : ZMod (2 ^ w)) - x + δ).val ≤ 2 * δ ↔ NatNear δ x y := by
  have e : (y : ZMod (2 ^ w)) - x + δ = ((y + δ : ℕ) : ZMod (2 ^ w)) - x := by
    push_cast
    ring
  rw [e, val_natCast_sub_natCast (by omega) (by omega)]
  unfold NatNear
  split_ifs <;> omega

/-- Membership in the cyclic window `[c, c + L] mod 2^w` splits into the two non-wrapping intervals
`[c, min (c + L) (2^w - 1)]` and (when `2^w ≤ c + L`) `[0, c + L - 2^w]`. -/
theorem cyclicWindow_iff {w c z L : ℕ} (hc : c < 2 ^ w) (hz : z < 2 ^ w) :
    ((z : ZMod (2 ^ w)) - c).val ≤ L ↔
      (c ≤ z ∧ z ≤ min (c + L) (2 ^ w - 1)) ∨ (2 ^ w ≤ c + L ∧ z ≤ c + L - 2 ^ w) := by
  rw [val_natCast_sub_natCast hz hc]
  split_ifs <;> omega

/-! ### 2. The `da-ROT` Functionality and Simulation Interface -/

section Ideal

variable (G : Type) [Fintype G] [Nonempty G]

/-- Ideal `da-ROT` key law: sender key `k_S` is uniform, and receiver key `k_R` equals `k_S` when
`b = true` and an independent uniform `u` when `b = false`. -/
@[expose] noncomputable def idealKeys (b : Bool) : PMF (G × G) :=
  (PMF.uniformOfFintype G).bind fun k =>
    (PMF.uniformOfFintype G).map fun u => (k, if b then k else u)

/-- Out of range (`b = false`), `idealKeys` is the uniform pair law on `G × G`. -/
theorem idealKeys_false : idealKeys G false = PMF.uniformOfFintype (G × G) := by
  simp only [idealKeys, Bool.false_eq_true, ↓reduceIte]
  exact PMF.uniformOfFintype_prod G G

variable {G}

private theorem eq_of_mem_support_idealKeys_true {p : G × G} (hp : p ∈ (idealKeys G true).support) :
    p.2 = p.1 := by
  unfold idealKeys at hp
  supp_cases hp with ⟨k, -, u, -, rfl⟩
  rfl

private theorem idealKeys_bind_snd {α : Type*} (b : Bool) (f : G → PMF α) :
    ((idealKeys G b).bind fun p => f p.2) = (PMF.uniformOfFintype G).bind f := by
  cases b <;> simp only [idealKeys, pmf_norm, PMF.bind_const, Bool.false_eq_true, ↓reduceIte]

end Ideal

/-- Joint triple `(keyS, keyR, viewR)` used by the receiver-side simulation target of a `da-ROT`
protocol. -/
structure ReceiverJoint (G VR : Type) where
  /-- Sender's output key `k_S`. -/
  keyS : G
  /-- Receiver's output key `k_R`. -/
  keyR : G
  /-- Receiver's protocol view `view_R`. -/
  viewR : VR

/-- A one-sided **distance-aware random OT** (`da-ROT`) protocol for a decidable proximity
relation `Near` on sender inputs `X` and receiver inputs `Y`, with key group `G`. One unified
execution law `exec x y : PMF Ω` carries sender key `keyS`, receiver key `keyR`, and both parties'
views, with exact joint `(keyS, keyR, viewR)` simulation security against a corrupt receiver
(`receiver_sim`) and standalone `(keyS, viewS)` input privacy against a corrupt sender
(`receiver_private`, without decoupling `keyR` from `viewS` out of range). -/
structure DaROTProtocol (X Y : Type) (Near : X → Y → Prop) [DecidableRel Near]
    (G : Type) [Fintype G] [Nonempty G] (Ω VS VR : Type) where
  /-- Joint execution law on sender input `x` and receiver input `y`. -/
  exec : X → Y → PMF Ω
  /-- Sender's output key. -/
  keyS : Ω → G
  /-- Receiver's output key. -/
  keyR : Ω → G
  /-- Sender's view. -/
  viewS : Ω → VS
  /-- Receiver's view. -/
  viewR : Ω → VR
  /-- Receiver-view simulator seeing only receiver input `y` and receiver key `k_R`. -/
  simR : Y → G → PMF VR
  /-- Receiver privacy: the sender's output and view `(keyS, viewS)` jointly have the same law
  for every receiver input (standalone corrupt-sender input privacy; does not decouple `keyR` from
  `viewS` out of range). -/
  receiver_private : ∀ x y y',
    (exec x y).map (fun ω => (keyS ω, viewS ω)) = (exec x y').map (fun ω => (keyS ω, viewS ω))
  /-- Sender privacy and joint key law: `(k_S, k_R, view_R)` is simulated from `idealKeys`. -/
  receiver_sim : ∀ x y, (exec x y).map (fun ω => (⟨keyS ω, keyR ω, viewR ω⟩ : ReceiverJoint G VR)) =
    (idealKeys G (decide (Near x y))).bind fun p => (simR y p.2).map fun v => ⟨p.1, p.2, v⟩

namespace DaROTProtocol

variable {X Y : Type} {Near : X → Y → Prop} [DecidableRel Near] {G : Type} [Fintype G]
  [Nonempty G] {Ω VS VR : Type} (P : DaROTProtocol X Y Near G Ω VS VR)

/-- **Unified key law**: output keys `(keyS, keyR)` always follow `idealKeys G (decide (Near x y))`.
-/
theorem daROT_keys (x : X) (y : Y) :
    (P.exec x y).map (fun ω => (P.keyS ω, P.keyR ω)) = idealKeys G (decide (Near x y)) := by
  have h := congrArg (PMF.map fun t : ReceiverJoint G VR => (t.keyS, t.keyR)) (P.receiver_sim x y)
  rw [PMF.map_comp, PMF.map_bind] at h
  have hconst : ∀ p : G × G,
      ((P.simR y p.2).map (fun v => (p.1, p.2))) = PMF.pure (p.1, p.2) := fun p =>
    PMF.map_const (P.simR y p.2) (p.1, p.2)
  simp only [PMF.map_comp, Function.comp_def, hconst] at h
  rw [h]
  exact PMF.bind_pure _

/-- **Exact near correctness**: whenever `Near x y`, every execution satisfies `keyR ω = keyS ω`. -/
theorem daROT_correct {x : X} {y : Y} (hxy : Near x y) {ω : Ω} (hω : ω ∈ (P.exec x y).support) :
    P.keyR ω = P.keyS ω := by
  have hmem : (P.keyS ω, P.keyR ω) ∈ (idealKeys G true).support := by
    rw [← decide_eq_true hxy, ← P.daROT_keys x y, PMF.support_map]
    exact ⟨ω, hω, rfl⟩
  exact eq_of_mem_support_idealKeys_true hmem

/-- **Out-of-range uniformity**: whenever `¬ Near x y`, `(keyS, keyR)` is uniform on `G × G`. -/
theorem daROT_outOfRange_uniform {x : X} {y : Y} (hxy : ¬ Near x y) :
    (P.exec x y).map (fun ω => (P.keyS ω, P.keyR ω)) = PMF.uniformOfFintype (G × G) := by
  rw [P.daROT_keys, decide_eq_false hxy, idealKeys_false]

/-- **Marginal sender privacy**: the receiver's output and view `(keyR, viewR)` jointly have the
same law for all sender inputs. -/
theorem daROT_sender_private (x x' : X) (y : Y) :
    (P.exec x y).map (fun ω => (P.keyR ω, P.viewR ω)) =
      (P.exec x' y).map (fun ω => (P.keyR ω, P.viewR ω)) := by
  have h (x : X) : (P.exec x y).map (fun ω => (P.keyR ω, P.viewR ω)) =
      (PMF.uniformOfFintype G).bind fun k => (P.simR y k).map fun v => (k, v) := by
    have h1 := congrArg (PMF.map fun t : ReceiverJoint G VR => (t.keyR, t.viewR))
      (P.receiver_sim x y)
    rw [PMF.map_comp, PMF.map_bind] at h1
    simp only [PMF.map_comp, Function.comp_def] at h1
    exact h1.trans
      (idealKeys_bind_snd (decide (Near x y)) fun k => (P.simR y k).map fun v => (k, v))
  rw [h, h]

end DaROTProtocol

/-- The ideal `da-ROT` functionality as a `DaROTProtocol` with trivial views. -/
@[expose] noncomputable def daROTIdeal {X Y : Type} (Near : X → Y → Prop) [DecidableRel Near]
    (G : Type) [Fintype G] [Nonempty G] : DaROTProtocol X Y Near G (G × G) Unit Unit where
  exec x y := idealKeys G (decide (Near x y))
  keyS p := p.1
  keyR p := p.2
  viewS _ := ()
  viewR _ := ()
  simR _ _ := PMF.pure ()
  receiver_private x y y' := by
    have h (b : Bool) : (idealKeys G b).map (fun p => (p.1, ())) =
        (PMF.uniformOfFintype G).map fun k => (k, ()) := by
      simp only [idealKeys, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hconst (a : G) : (PMF.uniformOfFintype G).map (fun _ => (a, ())) = PMF.pure (a, ()) :=
        PMF.map_const (PMF.uniformOfFintype G) (a, ())
      simp only [hconst]
      exact (PMF.bind_pure_comp _ _).symm
    rw [h, h]
  receiver_sim x y := by
    simp only [PMF.pure_map]
    exact (PMF.bind_pure_comp _ _).symm

/-! ### 3. Information-Theoretic 1D `da-ROT` in the Ideal Batched-OT Hybrid -/

section BatchOT

open Cslib.Crypto.Protocols.MPC

private theorem uniformOfFintype_bind_eval {G ι α : Type} [Fintype G] [Nonempty G] [Fintype ι]
    [DecidableEq ι] (i : ι) (F : G → PMF α) :
    ((PMF.uniformOfFintype (ι → G)).bind fun f => F (f i)) = (PMF.uniformOfFintype G).bind F := by
  rw [← PMF.uniformOfFintype_pi_map_eval (π := fun _ : ι => G) i, PMF.bind_map]
  rfl

variable {G : Type} [AddCommGroup G] {N : ℕ}

private def prefixSum (a : Fin N → G) (j : Fin N) : G :=
  ∑ i ∈ Finset.univ.filter (· < j), a i

private def botSenderQuery (m a : Fin N → G) : Fin N → Bool → G :=
  fun j b => if b then m j + prefixSum a j else a j

private def botChoice (c : Fin N) : Fin N → Bool :=
  fun j => decide (j = c)

private def botQuery (m a : Fin N → G) (c : Fin N) :
    (s : Fin 2) → (batchOTSpec N G).Query () s :=
  Fin.cases (botSenderQuery m a) (fun _ => botChoice c)

private def botAnswers (m a : Fin N → G) (c : Fin N) : Fin N → G :=
  batchOTAnswer (botQuery m a c) 1

private def botAnswersOf (v : G) (a : Fin N → G) (c : Fin N) : Fin N → G :=
  fun j => if j = c then v + prefixSum a j else a j

private def botDecode (ans : Fin N → G) (c : Fin N) : G :=
  ans c - prefixSum ans c

private theorem botAnswers_eq (m a : Fin N → G) (c : Fin N) :
    botAnswers m a c = botAnswersOf (m c) a c := by
  funext j
  change botSenderQuery m a j (botChoice c j) = botAnswersOf (m c) a c j
  by_cases h : j = c
  · subst h
    simp [botSenderQuery, botChoice, botAnswersOf]
  · simp [botSenderQuery, botChoice, botAnswersOf, h]

private theorem botDecode_botAnswersOf (v : G) (a : Fin N → G) (c : Fin N) :
    botDecode (botAnswersOf v a c) c = v := by
  have hpre : prefixSum (botAnswersOf v a c) c = prefixSum a c :=
    Finset.sum_congr rfl fun i hi => by
      simp [botAnswersOf, ne_of_lt (Finset.mem_filter.mp hi).2]
  simp [botDecode, hpre, botAnswersOf]

/-- Sender coins for `daROT1DOfBatchOT`: sender key `key`, fresh pads `pads`, and OT masks `masks`.
-/
structure BOTCoins (N : ℕ) (G : Type) where
  /-- Sender's output key `k_S`. -/
  key : G
  /-- Independent uniform pads `u_t` for far indices. -/
  pads : Fin N → G
  /-- Prefix-sum OT masks `a_t`. -/
  masks : Fin N → G

/-- Execution outcome of `daROT1DOfBatchOT`. -/
structure BOTOutcome (N : ℕ) (G : Type) where
  /-- Sender's coins (sender's view). -/
  coins : BOTCoins N G
  /-- Receiver's batched-OT answers (receiver's view). -/
  answers : Fin N → G
  /-- Receiver's decoded key `k_R`. -/
  keyR : G

variable [Fintype G] [Nonempty G] {X : Type} (Near : X → Fin N → Prop) [DecidableRel Near]

private def botMessages (x : X) (co : BOTCoins N G) : Fin N → G :=
  fun t => if Near x t then co.key else co.pads t

private def botOutcome (x : X) (c : Fin N) (co : BOTCoins N G) : BOTOutcome N G where
  coins := co
  answers := botAnswers (botMessages Near x co) co.masks c
  keyR := botDecode (botAnswers (botMessages Near x co) co.masks c) c

variable (G) in
/-- **Information-theoretic 1D `da-ROT` from ideal batched 1-out-of-2 OT** (`batchOTAnswer`):
prepares `m_t = k_S` when `Near x t` and fresh uniform `u_t` otherwise, transferring `m_c` via
prefix-sum 1-out-of-`N` reduction to `N` ideal 1-out-of-2 transfers. -/
noncomputable def daROT1DOfBatchOT :
    DaROTProtocol X (Fin N) Near G (BOTOutcome N G) (BOTCoins N G) (Fin N → G) where
  exec x c := (PMF.uniformOfFintype G).bind fun k =>
    (PMF.uniformOfFintype (Fin N → G)).bind fun u =>
      (PMF.uniformOfFintype (Fin N → G)).map fun a => botOutcome Near x c ⟨k, u, a⟩
  keyS ω := ω.coins.key
  keyR ω := ω.keyR
  viewS ω := ω.coins
  viewR ω := ω.answers
  simR c v := (PMF.uniformOfFintype (Fin N → G)).map fun a => botAnswersOf v a c
  receiver_private x c c' := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, botOutcome]
  receiver_sim x c := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, botOutcome, botMessages,
      botAnswers_eq, botDecode_botAnswersOf, idealKeys, pmf_norm, decide_eq_true_eq]
    refine congrArg _ (funext fun k => ?_)
    exact uniformOfFintype_bind_eval (G := G) c fun v =>
      (PMF.uniformOfFintype (Fin N → G)).map fun a =>
        (⟨k, if Near x c then k else v, botAnswersOf (if Near x c then k else v) a c⟩ :
          ReceiverJoint G (Fin N → G))

end BatchOT

/-! ### 4. `L_p` `da-ROT` in the Ideal Additive-Sharing Hybrid -/

section Lp

variable {G : Type} [Fintype G] [Nonempty G] {M T : ℕ} [NeZero M] {Ω VS VR : Type}

/-- `p`-th power distance sum `∑_j |x_j - y_j| ^ p` (for standard `L_p` power distances take
`p ≥ 1`, since `0 ^ 0 = 1` makes `lpPowDist 0 x y = d`). -/
@[expose] def lpPowDist {d : ℕ} (p : ℕ) (x y : Fin d → ℕ) : ℕ :=
  ∑ j, ((x j : ℤ) - y j).natAbs ^ p

/-- `L_p` proximity relation `∑_j |x_j - y_j| ^ p ≤ T` on bounded coordinates `Fin (D + 1)`. -/
@[expose] def LpNear {d D : ℕ} (p T : ℕ) (x y : Fin d → Fin (D + 1)) : Prop :=
  lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) ≤ T

instance {d D : ℕ} (p T : ℕ) : DecidableRel (LpNear (d := d) (D := D) p T) := fun x y =>
  inferInstanceAs (Decidable (lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) ≤ T))

/-- Threshold relation on additive shares in `ZMod M`: `(a + b).val ≤ T`. -/
@[expose] def ShareNear (M T : ℕ) (a b : ZMod M) : Prop :=
  (a + b).val ≤ T

instance (M T : ℕ) : DecidableRel (ShareNear M T) := fun a b =>
  inferInstanceAs (Decidable ((a + b).val ≤ T))

/-- `∑_j |x_j - y_j| ^ p` reduced modulo `M`. -/
@[expose] def lpShare {d D : ℕ} (M p : ℕ) (x y : Fin d → Fin (D + 1)) : ZMod M :=
  (lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) : ZMod M)

private theorem lpPowDist_le {d D : ℕ} (p : ℕ) (x y : Fin d → Fin (D + 1)) :
    lpPowDist p (fun j => (x j : ℕ)) (fun j => (y j : ℕ)) ≤ d * D ^ p := by
  unfold lpPowDist
  calc _ ≤ ∑ _j : Fin d, D ^ p := Finset.sum_le_sum fun j _ => by
        have hx := (x j).isLt
        have hy := (y j).isLt
        exact Nat.pow_le_pow_left (by dsimp only; omega) p
    _ = d * D ^ p := by simp

omit [NeZero M] in
/-- **No-wrap guard for `L_p` additive sharing**: if `d * D ^ p < M`, additive shares
`a + b = lpShare M p x y` satisfy `ShareNear M T a b ↔ LpNear p T x y`. -/
theorem shareNear_iff_lpNear {d D p : ℕ} (hM : d * D ^ p < M) {x y : Fin d → Fin (D + 1)}
    {a b : ZMod M} (hab : a + b = lpShare M p x y) : ShareNear M T a b ↔ LpNear p T x y := by
  rw [ShareNear, hab, lpShare, ZMod.val_natCast,
    Nat.mod_eq_of_lt ((lpPowDist_le p x y).trans_lt hM), LpNear]

/-- Execution outcome of `daROTLpOfAdditive`: additive distance shares paired with the inner
threshold `da-ROT` outcome. -/
structure LpOutcome (M : ℕ) (Ω : Type) where
  /-- Sender's additive share `s`. -/
  shareS : ZMod M
  /-- Receiver's additive share `lpShare - s`. -/
  shareR : ZMod M
  /-- Outcome of the inner threshold `da-ROT` on `(shareS, shareR)`. -/
  inner : Ω

variable {d D p : ℕ}

private noncomputable def lpSimR (P : DaROTProtocol (ZMod M) (ZMod M) (ShareNear M T) G Ω VS VR)
    (_y : Fin d → Fin (D + 1)) (k : G) : PMF (ZMod M × VR) :=
  (PMF.uniformOfFintype (ZMod M)).bind fun t => (P.simR t k).map fun v => (t, v)

/-- **`L_p` `da-ROT` in the ideal additive-sharing hybrid**: ideal additive sharing `(s, Σ - s)` of
`Σ = ∑_j |x_j - y_j| ^ p mod M` followed by one threshold `da-ROT` on the shares realizes
`LpNear p T` under the no-wrap guard `d * D ^ p < M`. -/
noncomputable def daROTLpOfAdditive
    (P : DaROTProtocol (ZMod M) (ZMod M) (ShareNear M T) G Ω VS VR) (hM : d * D ^ p < M) :
    DaROTProtocol (Fin d → Fin (D + 1)) (Fin d → Fin (D + 1)) (LpNear p T) G
      (LpOutcome M Ω) (ZMod M × VS) (ZMod M × VR) where
  exec x y := (PMF.uniformOfFintype (ZMod M)).bind fun s =>
    (P.exec s (lpShare M p x y - s)).map fun ω => ⟨s, lpShare M p x y - s, ω⟩
  keyS ω := P.keyS ω.inner
  keyR ω := P.keyR ω.inner
  viewS ω := (ω.shareS, P.viewS ω.inner)
  viewR ω := (ω.shareR, P.viewR ω.inner)
  simR := lpSimR P
  receiver_private x y y' := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg _ (funext fun s => ?_)
    have h := congrArg (PMF.map fun kv : G × VS => (kv.1, (s, kv.2)))
      (P.receiver_private s (lpShare M p x y - s) (lpShare M p x y' - s))
    simpa only [PMF.map_comp, Function.comp_def] using h
  receiver_sim x y := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [← PMF.uniformOfFintype_bind_equiv (Equiv.subLeft (lpShare M p x y))]
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have hinner (t : ZMod M) :
        ((P.exec (lpShare M p x y - t) t).map fun ω =>
            (⟨P.keyS ω, P.keyR ω, (t, P.viewR ω)⟩ : ReceiverJoint G (ZMod M × VR))) =
          (idealKeys G (decide (LpNear p T x y))).bind fun q =>
            (P.simR t q.2).map fun v => ⟨q.1, q.2, (t, v)⟩ := by
      have h := congrArg (PMF.map fun z : ReceiverJoint G VR =>
          (⟨z.keyS, z.keyR, (t, z.viewR)⟩ : ReceiverJoint G (ZMod M × VR)))
        (P.receiver_sim (lpShare M p x y - t) t)
      simp only [PMF.map_comp, Function.comp_def, PMF.map_bind] at h
      rw [h, decide_eq_decide.mpr (shareNear_iff_lpNear hM (sub_add_cancel _ _))]
    simp only [hinner, lpSimR, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _

end Lp

/-! ### 5. Concrete Non-Vacuity and Sharpness Witness -/

/- Concrete boundary and non-vacuity checks on `w = 4, 2 ^ w = 16, B = 8, δ = 2, G = ZMod 17`:
checks the concrete wraparound false match `ModBand 4 2 0 14` with `¬ NatNear 2 0 14`, the clamped
interval `[0, 2]` at `y = 0`, the shifted window at `(2, 0)` and cyclic window wraparound at
`c = 14, z = 1, L = 4`, the `ShareNear` wraparound false match at the boundary `M = d * D ^ p = 8`,
and match / out-of-range blinding for `daROT1DOfBatchOT` and `daROTLpOfAdditive` at `M = 17`. -/
private example :
    let P1D := daROT1DOfBatchOT (ZMod 17) (fun (x : ℕ) (t : Fin 8) => NatNear 2 x t)
    let PLp := daROTLpOfAdditive (d := 2) (D := 2) (p := 2)
      (daROTIdeal (ShareNear 17 2) (ZMod 17)) (by decide)
    (ModBand 4 2 0 14 ∧ ¬ NatNear 2 0 14) ∧
      ((0 - 2 ≤ 2 ∧ 2 ≤ min (2 ^ 4 - 1) (0 + 2)) ∧ NatNear 2 2 0) ∧
      (((0 : ZMod 16) - 2 + 2).val ≤ 2 * 2 ∧ NatNear 2 2 0) ∧
      (((1 : ZMod 16) - 14).val ≤ 4 ∧ 2 ^ 4 ≤ 14 + 4 ∧ 1 ≤ 14 + 4 - 2 ^ 4) ∧
      (ShareNear 8 2 0 (lpShare (D := 2) 8 2 ![2, 2] ![0, 0]) ∧
        ¬ LpNear (D := 2) 2 2 ![2, 2] ![0, 0]) ∧
      (∀ ω ∈ (P1D.exec 1 0).support, P1D.keyR ω = P1D.keyS ω) ∧
      ((P1D.exec 5 0).map (fun ω => (P1D.keyS ω, P1D.keyR ω)) =
        PMF.uniformOfFintype (ZMod 17 × ZMod 17)) ∧
      (∀ ω ∈ (PLp.exec ![1, 1] ![0, 0]).support, PLp.keyR ω = PLp.keyS ω) ∧
      ((PLp.exec ![2, 2] ![0, 0]).map (fun ω => (PLp.keyS ω, PLp.keyR ω)) =
        PMF.uniformOfFintype (ZMod 17 × ZMod 17)) := by
  intro P1D PLp
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨(shiftedWindow_iff_natNear (w := 4) (δ := 2) (B := 8) (by decide) (by decide) (by decide)).mpr
      (by decide), by decide⟩,
    ⟨(cyclicWindow_iff (w := 4) (c := 14) (z := 1) (L := 4) (by decide) (by decide)).mpr
      (Or.inr (by decide)), by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    fun ω hω => P1D.daROT_correct (by decide) hω,
    P1D.daROT_outOfRange_uniform (by decide),
    fun ω hω => PLp.daROT_correct (by decide) hω,
    PLp.daROT_outOfRange_uniform (by decide)⟩

end Cslib.Crypto.Protocols.DistanceAwareOT
