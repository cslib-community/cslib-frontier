/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

-- `import all` reads the fixtures of these test modules (the routing signatures and the
-- reference-board client of the CTR_DRBG core), which they keep private.
import all CslibFrontierTests.CtrDrbg8.Routing
import all CslibFrontierTests.CtrDrbg8ReferenceBoard
import CslibFrontier.Languages.Digital.RoutingSignature
import CslibFrontier.Foundations.Data.List.Blocks

/-! # The dual-rail CTR_DRBG core with symmetric routing, on the reference board

`CslibFrontierTests.CtrDrbg8ReferenceBoard` assumes that the two rails of every pair have load
capacitances in a box of width `ΔC`, whatever the router did. Here that hypothesis is replaced,
for most pairs, by the routing itself.

**The routed design.** `tools/hw/ctr-drbg8/build.sh` places the two rails of every pair on
adjacent logic cells of one PLB and copies the routing of one rail onto the other, resource type
by resource type (nextpnr scripts, untrusted). The extracted routing signatures
(`CslibFrontierTests.CtrDrbg8.routes`, untrusted) give, for each of the 2363 gate pairs, the
number of routing resources of each of 11 types that each rail occupies. 2303 pairs have equal
signatures (97.5 %; 87.9 % without the constraints).

**The declared capacitance model.**

* A rail of a gate pair occupies resources whose types are those of its signature, and its load
  capacitance is the sum of theirs; every resource of type `t` has a capacitance within `δ t` of
  a nominal `c t` (`hroute`). Then a pair with equal signatures has
  `|C_t - C_f| ≤ ∑ t, n t * 2 δ t` (`Cslib.Digital.abs_sum_sub_sum_le_of_perm`).
* The 13 input pairs and the 60 gate pairs whose signatures differ keep a declared mismatch
  `|C_t - C_f| ≤ ΔCu` (`hunm`).
* The raw register outputs stay the declared residual of the reference-board client (`C_reg`).

Summing over the matched pairs, the type counts are `Ntot` (`ntot_eq`, checked by the kernel), so
the mismatch of the whole record is at most `2 ∑ t, Ntot t * δ t + 73 ΔCu`
(`sum_abs_C_sub_le_routed`), and the combined condition for `2^-44` becomes

  `2 ∑ t, Ntot t * δ t + 73 ΔCu + 2110 C_reg ≤ 17 pF`

(`ctrDrbg8_routed_reference_board`), with `Ntot = [1034, 1935, 3855, 1274, 4, 26, 275, 523, 0,
2, 1]` resources of the types `lc_internal`, `local_g`, `lutff:in`, `lutff:out`, `sp12_h_r`,
`sp12_v_b`, `sp4_h_r`, `sp4_v_b`, `span12_horz`, `span12_vert`, `span4_vert`. For example
`δ t ≤ 0.5 fF` for every type, `ΔCu ≤ 20 fF` and `C_reg ≤ 2 fF` give
`8.93 + 1.46 + 4.22 = 14.61 pF`.

**Out of scope.** Coupling between wires: a resource's capacitance is a number in its interval,
whatever its neighbours carry, so crosstalk from secret-dependent neighbouring nets (and the
Miller effect of a neighbour switching the other way) is not modelled. Capacitances inside the
logic cells beyond their pins (the LUT's internal multiplexer) are outside the routing model.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CtrDrbg8RoutingBoard

open Set Matrix Finset Cslib Cslib.Digital Cslib.CtrDrbg Cslib.Electrical
  CslibFrontierTests.NoiseFloor CslibFrontierTests.L1GainCertificate
  CslibFrontierTests.SupplyFilterTraces CslibFrontierTests.CtrDrbgSampledNoise
  CslibFrontierTests.CtrDrbg8 CslibFrontierTests.CtrDrbg8ReferenceBoard

/-- Whether the two rails of a gate pair have equal routing signatures. -/
def matched (e : List ℕ × List ℕ) : Bool := e.1 == e.2

/-- The resource counts of the matched pairs of a list of signatures, by type. -/
def ntotOf (L : List (List ℕ × List ℕ)) : List ℕ :=
  (List.range 11).map fun t => ((L.filter matched).map (·.1.getD t 0)).sum

/-- The resource counts of the matched gate pairs, by type. -/
def ntot : List ℕ := ntotOf routes

/-- **The kernel's count of the matched pairs' resources.** -/
theorem ntot_eq : ntot = [1034, 1935, 3855, 1274, 4, 26, 275, 523, 0, 2, 1] := by decide +kernel

/-- There are 2363 gate pairs, 60 of them unmatched, and every signature lists 11 types. -/
theorem routes_facts : routes.length = 2363 ∧
    (routes.filter fun e => decide ¬(matched e = true)).length = 60 ∧
    routes.all (fun e => e.1.length == 11) = true := by decide +kernel

/-- The bound of one gate pair: `∑ t, n t * 2 δ t` if its signatures are equal, `ΔCu` otherwise. -/
noncomputable def bound (δ : ℕ → ℝ) (Δu : ℝ) (e : List ℕ × List ℕ) : ℝ :=
  if matched e then ((typesOf e.1).map fun t => 2 * δ t).sum else Δu

/-- A sum of per-type sums over a list is the per-type sum of the totals. -/
theorem sum_sum_comm (g : ℕ → ℝ) : ∀ M : List (List ℕ × List ℕ),
    (M.map fun e => ((List.range 11).map fun t => (e.1.getD t 0 : ℝ) * g t).sum).sum =
      ((List.range 11).map fun t => ((M.map (·.1.getD t 0)).sum : ℝ) * g t).sum
  | [] => by simp
  | e :: M => by
    simp only [List.map_cons, List.sum_cons, sum_sum_comm g M, add_mul,
      List.sum_map_add]

/-- **The bounds of a list of pairs, summed**: `2 ∑ t, N t * δ t + (unmatched) ΔCu`, for
signatures that list 11 types. -/
theorem sum_bound_of (L : List (List ℕ × List ℕ)) (hlen : ∀ e ∈ L, e.1.length = 11)
    (δ : ℕ → ℝ) (Δu : ℝ) :
    (L.map (bound δ Δu)).sum =
      2 * ((List.range 11).map fun t => ((ntotOf L).getD t 0 : ℝ) * δ t).sum +
        (L.filter fun e => decide ¬(matched e = true)).length * Δu := by
  have hb : (L.map (bound δ Δu)) = L.map fun e => if matched e = true then
      ((List.range 11).map fun t => (e.1.getD t 0 : ℝ) * (2 * δ t)).sum else Δu :=
    List.map_congr_left fun e he => by rw [bound, sum_typesOf, hlen e he]
  rw [hb, List.sum_map_ite, sum_sum_comm, List.map_const', List.sum_replicate, nsmul_eq_mul,
    ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun t ht => ?_)) rfl
  rw [List.mem_range] at ht
  simp only [ntotOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some, Nat.cast_list_sum, List.map_map, Function.comp_def,
    Bool.decide_eq_true]
  ring

/-- **The bounds of the gate pairs, summed**: `2 ∑ t, Ntot t * δ t + 60 ΔCu`. -/
theorem sum_bound (δ : ℕ → ℝ) (Δu : ℝ) :
    (routes.map (bound δ Δu)).sum =
      2 * ((List.range 11).map fun t => (ntot.getD t 0 : ℝ) * δ t).sum + 60 * Δu := by
  rw [sum_bound_of routes (by simpa using List.all_eq_true.1 routes_facts.2.2), routes_facts.2.1]
  rfl

/-- **The record's mismatch with routing signatures.** -/
theorem sum_abs_C_sub_le_routed {C : ℕ → ℝ} {c δ : ℕ → ℝ} {Δu : ℝ}
    (hroute : ∀ i < 2363, matched (routes.getD i ([], [])) = true → ∀ r < 2,
      ∃ l : List (ℕ × ℝ), (l.map Prod.fst).Perm (typesOf (routes.getD i ([], [])).1) ∧
        C (2 * (1068 + i) + r) = (l.map Prod.snd).sum ∧ ∀ x ∈ l, |x.2 - c x.1| ≤ δ x.1)
    (hunm : ∀ k < 3431, (k < 13 ∨ (1068 ≤ k ∧ matched (routes.getD (k - 1068) ([], [])) = false)) →
      |C (2 * k) - C (2 * k + 1)| ≤ Δu) (K : ℕ) :
    ∑ j, |(coreDecl C K).C j true - (coreDecl C K).C j false| ≤
      2 * ((List.range 11).map fun t => (ntot.getD t 0 : ℝ) * δ t).sum + 73 * Δu := by
  rw [coreDecl, DualRailNetlist.sum_abs_toDeclared_C]
  simp only [Netlist.canonicalDualRail, ctrDrbg8_signalCount, canonicalPairs, List.map_map,
    Function.comp_def]
  rw [list_sum_map_range, ← sum_range_add_sum_Ico _ (by norm_num : 13 ≤ 3431),
    ← sum_Ico_consecutive _ (by norm_num : 13 ≤ 1068) (by norm_num : 1068 ≤ 3431)]
  -- the input pairs, the register pairs and the gate pairs
  have h1 : ∑ k ∈ range 13, |modelC C (2 * k) - modelC C (2 * k + 1)| ≤ 13 * Δu := by
    refine (sum_le_sum (g := fun _ => Δu) fun k hk => ?_).trans
      (by rw [sum_const, card_range, nsmul_eq_mul]; norm_num)
    rw [Finset.mem_range] at hk
    simp only [modelC, show ¬(26 ≤ 2 * k ∧ 2 * k < 2136) by omega,
      show ¬(26 ≤ 2 * k + 1 ∧ 2 * k + 1 < 2136) by omega, ↓reduceIte]
    exact hunm k (by omega) (.inl hk)
  have h2 : ∑ k ∈ Ico 13 1068, |modelC C (2 * k) - modelC C (2 * k + 1)| = 0 :=
    sum_eq_zero fun k hk => by
      rw [Finset.mem_Ico] at hk
      simp [modelC, show 26 ≤ 2 * k ∧ 2 * k < 2136 by omega,
        show 26 ≤ 2 * k + 1 ∧ 2 * k + 1 < 2136 by omega]
  have h3 : ∑ i ∈ range (3431 - 1068), |modelC C (2 * (1068 + i)) - modelC C (2 * (1068 + i) + 1)|
      ≤ (routes.map (bound δ Δu)).sum := by
    rw [← List.map_getD_range routes ([], []), List.map_map, routes_facts.1,
      ← list_sum_map_range]
    refine List.sum_le_sum fun i hi => ?_
    rw [List.mem_range] at hi
    simp only [Function.comp_apply, modelC, show ¬(26 ≤ 2 * (1068 + i) ∧ 2 * (1068 + i) < 2136)
      by omega, show ¬(26 ≤ 2 * (1068 + i) + 1 ∧ 2 * (1068 + i) + 1 < 2136) by omega, ↓reduceIte]
    unfold bound
    split_ifs with hm
    · obtain ⟨l₀, hp₀, hc₀, hδ₀⟩ := hroute i hi hm 0 (by norm_num)
      obtain ⟨l₁, hp₁, hc₁, hδ₁⟩ := hroute i hi hm 1 (by norm_num)
      rw [add_zero] at hc₀
      rw [hc₀, hc₁]
      exact (abs_sum_sub_sum_le_of_perm (hp₀.trans hp₁.symm) hδ₀ hδ₁).trans_eq
        (hp₀.map _).sum_eq
    · exact hunm (1068 + i) (by omega)
        (.inr ⟨by omega, by simpa using hm⟩)
  rw [h2, sum_Ico_eq_sum_range]
  linarith [sum_bound δ Δu]

/-- **The dual-rail CTR_DRBG core with symmetric routing on the reference board.** As
`ctrDrbg8_reference_board`, with the capacitance box replaced by the routing model: every rail of
a gate pair with equal signatures occupies resources of the types of its signature, each within
`δ t` of a nominal `c t` (`hroute`); the input pairs and the unmatched gate pairs differ by at
most `ΔCu` (`hunm`). If `2 ∑ t, Ntot t * δ t + 73 ΔCu + 2110 C_reg ≤ 17 pF`, the next output is
`2^-44`-close to a uniform block. -/
theorem ctrDrbg8_routed_reference_board {Block : Type} [Fintype Block] [DecidableEq Block]
    [Nonempty Block] (hB : Fintype.card Block = 2 ^ 128) {O γ : Type} [MeasurableSpace O]
    [Countable O] [DiscreteMeasurableSpace O] (c : Counter Block) {C cap δ : ℕ → ℝ}
    {Δu Creg : ℝ} (hδ : ∀ t, 0 ≤ δ t) (hΔu : 0 ≤ Δu) (hCreg : 0 ≤ Creg)
    (hroute : ∀ i < 2363, matched (routes.getD i ([], [])) = true → ∀ r < 2,
      ∃ l : List (ℕ × ℝ), (l.map Prod.fst).Perm (typesOf (routes.getD i ([], [])).1) ∧
        C (2 * (1068 + i) + r) = (l.map Prod.snd).sum ∧ ∀ x ∈ l, |x.2 - cap x.1| ≤ δ x.1)
    (hunm : ∀ k < 3431, (k < 13 ∨ (1068 ≤ k ∧ matched (routes.getD (k - 1068) ([], [])) = false)) →
      |C (2 * k) - C (2 * k + 1)| ≤ Δu)
    (hcond : 2 * ((List.range 11).map fun t => (ntot.getD t 0 : ℝ) * δ t).sum + 73 * Δu +
      2110 * Creg ≤ 17 / 10 ^ 12) (K : ℕ)
    (run : Fin (2 ^ 40) → Fin 4 → Call Block → ctrDrbg8.canonicalDualRail.ValidRun)
    {res : Fin (2 ^ 40) → Fin 4 → Call Block → ℕ → ℝ}
    (hres : ∀ j i y k, 0 ≤ res j i y k ∧ res j i y k ≤ 2110 * Creg * (6 / 5))
    {u : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 1 → ℝ}
    {x : Fin (2 ^ 40) → Fin 4 → Call Block → ℝ → Fin 2 → ℝ}
    (hx : ∀ j i y, lcG.toSystem.IsSolutionOn (u j i y) (x j i y) (Ici 0))
    (hu : ∀ j i y, ContinuousOn (u j i y) (Ici 0)) (h₀ : ∀ j i y y', x j i y 0 = x j i y' 0)
    (hR : ∀ j i y s, 0 ≤ s → u j i y s 0 = (coreDecl C K).current (run j i y) s +
      pulseTrain (res j i y) (coreDecl C K).pulse (coreDecl C K).T (coreDecl C K).K s)
    {τ : Fin (2 ^ 40) → Fin 4 → Fin 103 → ℝ} (hτ : ∀ j i k, 0 ≤ τ j i k)
    {T I A : Fin (2 ^ 40 * 4) → ℝ} (hT : ∀ t, 273 ≤ T t) (hI : ∀ t, 1 / 10000 ≤ |I t|)
    (hA : ∀ t, A t ∈ Set.Icc 90 110) {Kc : Fin (2 ^ 40 * 4) → Matrix (Fin 103) (Fin 103) ℝ}
    (hK : ∀ t, WienerKhinchin (portPSD
      (fun k s => noise.acResponse noiseParsed.parsed.probes
        (ParamNetlist.pt s fun _ => (A t : ℂ)) 0 k)
      (fun k _ => (sources k).psd (T t) (I t))) 2000000 (Kc t))
    {Q : (Fin (2 ^ 40 * 4) → Fin 103 → ℝ) → O} (hQ : Measurable Q)
    (Adv : View (2 ^ 40) Block O → Block →
      ProbOracleComp (IdealCipher.Spec (Block × Block) Block) γ)
    (hAdv : ∀ v ch, (Adv v ch).IsQueryBounded (2 ^ 80)) :
    Probability.CloseTo
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) Kc Q) Adv true)
      (nextOutput c (2 ^ 40) (corrLeak c (fun j i y k => (lcG.toSystem.C *ᵥ x j i y (τ j i k) +
        lcG.toSystem.D *ᵥ u j i y (τ j i k)) 0) Kc Q) Adv false)
      (ENNReal.ofReal (2⁻¹ ^ 44)) := by
  set M := 2 * ((List.range 11).map fun t => (ntot.getD t 0 : ℝ) * δ t).sum + 73 * Δu
  have hM : 0 ≤ M := by
    have : 0 ≤ ((List.range 11).map fun t => (ntot.getD t 0 : ℝ) * δ t).sum :=
      List.sum_nonneg fun z hz => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
        exact mul_nonneg (Nat.cast_nonneg _) (hδ t)
    positivity
  refine reference_board hB c hT hI hA hK (fun j i y y' => ?_) hQ Adv hAdv
  have hcur (s : ℝ) (hs : 0 ≤ s) : |u j i y s 0 - u j i y' s 0| ≤
      (M + 2110 * Creg) * (6 / 5) * (2 / (1 / 10 ^ 7)) := by
    rw [hR j i y s hs, hR j i y' s hs]
    refine ((coreDecl C K).abs_current_add_sub_le_sum (hres j i y) (hres j i y') _ _ s).trans ?_
    have hV : (coreDecl C K).V = 6 / 5 := rfl
    have hP : (coreDecl C K).P = 2 / (1 / 10 ^ 7) := rfl
    rw [hV, hP]
    gcongr
    nlinarith [sum_abs_C_sub_le_routed (δ := δ) (c := cap) hroute hunm K]
  exact (sum_sq_output_sub_le_of_abs_sub_le (hx j i y) (hx j i y') (hu j i y) (hu j i y')
    (h₀ j i y y') (fun _ _ j' h => absurd (Fin.fin_one_eq_zero j') h) hcur 0 lc_l1.1 lc_gain_le
    (hτ j i)).trans (core_signal_le (by positivity) hcond)

end CslibFrontierTests.CtrDrbg8RoutingBoard
