/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Multiprover
public import CslibFrontier.Computability.Complexity.Classes.QIP
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar

/-!
# Quantum multiprover interactive proofs

The verifier uses polynomially many rounds and provers. Independent local responses may use
an arbitrary shared finite-dimensional quantum state [KobayashiMatsumoto2003, §3.2].

A single-prover quantum interactive proof (`Cslib.Complexity.QIP`) is the one-prover special
case: on completeness the single prover starts in `|0⟩`, and on soundness any initial prover
private state either leaves a zero-exchange verifier's outcome unchanged or is prepared from
`|0⟩` inside the first prover turn (`Cslib.Complexity.PromiseQIP_subset_PromiseQMIP`,
`Cslib.Complexity.QIP_subset_QMIP`).

## Main definitions

* `Cslib.Complexity.PromiseQMIP` and `Cslib.Complexity.QMIP`: the promise and language classes.

## Main results

* `Cslib.Complexity.PromiseQIP_subset_PromiseQMIP` and `Cslib.Complexity.QIP_subset_QMIP`:
  `QIP ⊆ QMIP` for promise problems and languages.
-/

public section

namespace Cslib.Complexity

open Cslib.Quantum Turing.MultiTapeTM

/-- Quantum multiprover interactive proofs with unrestricted finite prior entanglement. -/
@[expose] def PromiseQMIP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ V : UniformMultiproverVerifier,
    (∀ a ∈ X.yes, ∃ (p : ℕ) (state : Qubits (V.proverCount (enc a).length * p))
      (strategy : V.Strategy (enc a).length p), ‖state‖ = 1 ∧
      2 / 3 ≤ V.acceptProb (enc a) state strategy) ∧
    (∀ a ∈ X.no, ∀ (p : ℕ) (state : Qubits (V.proverCount (enc a).length * p))
      (strategy : V.Strategy (enc a).length p), ‖state‖ = 1 →
      V.acceptProb (enc a) state strategy ≤ 1 / 3)}

/-- Quantum multiprover interactive proofs for languages, with soundness on the complement. -/
@[expose] def QMIP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQMIP enc}

section QIPInclusion

/-- View a single-prover interactive verifier as a one-prover multiprover verifier. -/
private abbrev singleProver (V : UniformInteractiveVerifier) : UniformMultiproverVerifier where
  toUniformInteractiveVerifier := V
  proverCount _ := 1
  messagePerProver := V.messageWidth
  computableInPolyTime_proverCount := .const 1
  computableInPolyTime_messagePerProver := V.computableInPolyTime_messageWidth
  proverCount_pos _ := Nat.one_pos
  messageWidth_eq _ := (Nat.one_mul _).symm

/-- Reindex a qubit register along an equality of widths. -/
private noncomputable def castQubits {a b : ℕ} (h : a = b) : Qubits a ≃ₗᵢ[ℂ] Qubits b :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool))

private theorem castQubits_apply {a b : ℕ} (h : a = b) (ψ : Qubits a) (y : Fin b → Bool) :
    (castQubits h ψ).ofLp y = ψ.ofLp (y ∘ finCongr h) := by
  simp only [castQubits, LinearIsometryEquiv.piLpCongrLeft_apply]
  congr 1

private theorem agreeOff_natAdd_iff {m p : ℕ} (y x : Fin (m + p) → Bool) :
    AgreeOff (Fin.natAddEmb m) y x ↔ y ∘ Fin.castAddEmb p = x ∘ Fin.castAddEmb p := by
  constructor
  · intro h
    ext i
    exact h (Fin.castAddEmb p i) fun k hk => by
      have := congrArg Fin.val hk
      simp at this
      omega
  · intro h j hj
    have hlt : j.val < m := by
      by_contra hge
      exact hj ⟨j.val - m, by omega⟩ (Fin.ext (by simp; omega))
    exact congrFun h ⟨j.val, hlt⟩

private theorem agreeOff_castAdd_glue_iff {m p : ℕ}
    (y x₀ : Fin (m + p) → Bool) (z : Fin p → Bool) :
    AgreeOff (Fin.castAddEmb p) y (glue (Fin.natAddEmb m) z x₀) ↔ z = y ∘ Fin.natAddEmb m := by
  constructor
  · intro h
    ext i
    have hi : ∀ k : Fin m, Fin.castAddEmb p k ≠ Fin.natAddEmb m i := fun k hk => by
      have := congrArg Fin.val hk
      simp at this
      omega
    rw [← glue_apply_emb (Fin.natAddEmb m) z x₀ i]
    exact (h (Fin.natAddEmb m i) hi).symm
  · rintro rfl j hj
    have hge : m ≤ j.val := by
      by_contra hlt
      exact hj ⟨j.val, by omega⟩ (Fin.ext rfl)
    have hmem : j = Fin.natAddEmb m ⟨j.val - m, by omega⟩ := Fin.ext (by simp; omega)
    rw [hmem, glue_apply_emb]
    rfl

private theorem proverWires_singleProver (V : UniformInteractiveVerifier) (n p : ℕ) :
    (V.proverWires n p).trans (finCongr (by rw [Nat.one_mul])).toEmbedding =
      (singleProver V).proverWires n p 0 := by
  ext a
  refine Fin.addCases (fun k => ?_) (fun r => ?_) a
  · simp [UniformMultiproverVerifier.proverWires, UniformMultiproverVerifier.allProverWires,
      UniformInteractiveVerifier.proverWires, finSumFinEquiv_symm_apply_castAdd]
  · simp [UniformMultiproverVerifier.proverWires, UniformMultiproverVerifier.allProverWires,
      UniformInteractiveVerifier.proverWires, finSumFinEquiv_symm_apply_natAdd]

private theorem interaction_singleProver (V : UniformInteractiveVerifier) (n p : ℕ)
    (s : V.Strategy n p) :
    (singleProver V).interaction n (fun j _ => s j) =
      (V.interaction n s).mapWires (finCongr (by rw [Nat.one_mul])).toEmbedding := by
  let e : Fin (V.privateWidth n + V.messageWidth n + p) ↪
      Fin (V.privateWidth n + V.messageWidth n + 1 * p) :=
    (finCongr (by rw [Nat.one_mul])).toEmbedding
  have hV : (V.verifierWires n p).trans e = V.verifierWires n (1 * p) := by
    ext i
    rfl
  have hP := proverWires_singleProver V n p
  simp only [UniformMultiproverVerifier.interaction, UniformInteractiveVerifier.interaction,
    Circuit.mapWires_append, Circuit.mapWires_mapWires]
  congr 1
  simp only [Circuit.mapWires, List.map_flatten, List.map_ofFn]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))
  simp only [Function.comp_apply, List.ofFn_succ, List.ofFn_zero, List.map_append,
    List.map_cons, List.map_nil]
  congr 1
  · change _ = (Circuit.mapWires (V.verifierWires n p) _).mapWires e
    rw [Circuit.mapWires_mapWires, hV]
    rfl
  · simp [PlacedGate.mapWires, hP]

private theorem embedState_cast_eq (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (state : Qubits (1 * p)) :
    let m := V.privateWidth x.length + V.messageWidth x.length
    let e : Fin (m + p) ↪ Fin (m + 1 * p) := (finCongr (by rw [Nat.one_mul])).toEmbedding
    embedState e (inputState (m + 1 * p) x)
        (embedState (Fin.natAddEmb m) (inputState (m + p) x) (castQubits (Nat.one_mul p) state)) =
      embedState (Fin.natAddEmb m) (inputState (m + 1 * p) x) state := by
  intro m e
  ext y
  have he : AgreeOff e y (inputState (m + 1 * p) x) := fun j hj =>
    (hj ((finCongr (by rw [Nat.one_mul])).symm j) ((finCongr _).apply_symm_apply j)).elim
  rw [embedState_apply, ite_eq_left he, embedState_apply, embedState_apply, castQubits_apply]
  have hiff : AgreeOff (Fin.natAddEmb m) (y ∘ e) (inputState (m + p) x) ↔
      AgreeOff (Fin.natAddEmb m) y (inputState (m + 1 * p) x) := by
    simp only [agreeOff_natAdd_iff, funext_iff, Function.comp_apply, inputState]
    rfl
  rw [if_congr hiff rfl rfl]
  split_ifs
  · exact congrArg state.ofLp (funext fun i => congrArg y (Fin.ext rfl))
  · rfl

private theorem acceptProb_singleProver (V : UniformInteractiveVerifier) (x : List Bool) {p : ℕ}
    (state : Qubits (1 * p)) (strategy : (singleProver V).Strategy x.length p) :
    (singleProver V).acceptProb x state strategy =
      measureProb ((V.interaction x.length (fun j => strategy j 0)).eval
        (embedState (Fin.natAddEmb (V.privateWidth x.length + V.messageWidth x.length))
          (inputState _ x) (castQubits (Nat.one_mul p) state))) (accepting _) := by
  let m := V.privateWidth x.length + V.messageWidth x.length
  let e : Fin (m + p) ↪ Fin (m + 1 * p) := (finCongr (by rw [Nat.one_mul])).toEmbedding
  have hmp : 0 < m + p := by have := V.privateWidth_pos x.length; omega
  have hm1p : 0 < m + 1 * p := by omega
  change measureProb (((singleProver V).interaction x.length strategy).eval
    (embedState (Fin.natAddEmb m) (inputState (m + 1 * p) x) state)) (accepting (m + 1 * p)) = _
  have hstrat : strategy = fun j _ => strategy j 0 := by
    ext j i : 2
    exact congrArg (strategy j) (Subsingleton.elim i 0)
  rw [hstrat, interaction_singleProver, ← embedState_cast_eq V x state,
    Circuit.eval_mapWires_embedState]
  exact measureProb_embedState_accepting hmp hm1p e rfl _ _

private theorem embedState_inputState_ket_false (V : UniformInteractiveVerifier)
    (x : List Bool) (p : ℕ) :
    let m := V.privateWidth x.length + V.messageWidth x.length
    embedState (Fin.natAddEmb m) (inputState (m + p) x) (ket fun _ => false) =
      ket (inputState (m + p) x) := by
  intro m
  rw [embedState_ket]
  congr 1
  ext j
  by_cases hj : ∃ i : Fin p, Fin.natAddEmb m i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [glue_apply_emb, inputState]
    have hle : x.length ≤ m + i.val := by have := V.le_privateWidth x.length; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
  · exact glue_of_not _ _ _ (forall_not_of_not_exists hj)

private theorem acceptProb_singleProver_ket_false (V : UniformInteractiveVerifier)
    (x : List Bool) {p : ℕ} (s : V.Strategy x.length p) :
    (singleProver V).acceptProb x (ket fun _ => false) (fun j _ => s j) = V.acceptProb x s := by
  rw [acceptProb_singleProver]
  have hcast : castQubits (Nat.one_mul p) (ket fun _ => false) = ket (fun _ => false) := by
    ext y
    rw [castQubits_apply, ket_apply, ket_apply]
    refine if_congr ⟨fun h => funext fun i => ?_,
      fun h => funext fun i => congrFun h (finCongr (Nat.one_mul p) i)⟩ rfl rfl
    simpa using congrFun h ((finCongr (Nat.one_mul p)).symm i)
  rw [hcast, embedState_inputState_ket_false]
  rfl

private theorem embedState_natAdd_eq_sum {m p : ℕ} (x₀ : Fin (m + p) → Bool) (ψ : Qubits p) :
    embedState (Fin.natAddEmb m) x₀ ψ =
      ∑ z : Fin p → Bool, ψ.ofLp z •
        embedState (Fin.castAddEmb p) (glue (Fin.natAddEmb m) z x₀)
          (ket (x₀ ∘ Fin.castAddEmb p)) := by
  ext y
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    embedState_apply, agreeOff_castAdd_glue_iff, ket_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (y ∘ Fin.natAddEmb m), ite_eq_left (Finset.mem_univ _)]
  simp only [agreeOff_natAdd_iff]
  split_ifs <;> simp

private theorem measureProb_eval_castAdd_embedState {m p : ℕ} (hm : 0 < m)
    (C : Circuit m) (x₀ : Fin (m + p) → Bool) (ψ : Qubits p) (hψ : ‖ψ‖ = 1) :
    measureProb ((C.mapWires (Fin.castAddEmb p)).eval (embedState (Fin.natAddEmb m) x₀ ψ))
        (accepting (m + p)) =
      measureProb (C.run (x₀ ∘ Fin.castAddEmb p)) (accepting m) := by
  have heval : (C.mapWires (Fin.castAddEmb p)).eval (embedState (Fin.natAddEmb m) x₀ ψ) =
      ∑ z : Fin p → Bool, ψ.ofLp z •
        embedState (Fin.castAddEmb p) (glue (Fin.natAddEmb m) z x₀)
          (C.run (x₀ ∘ Fin.castAddEmb p)) := by
    rw [embedState_natAdd_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, Circuit.eval_mapWires_embedState]
    rfl
  have hamp (u : Fin m → Bool) (z : Fin p → Bool) :
      ((C.mapWires (Fin.castAddEmb p)).eval (embedState (Fin.natAddEmb m) x₀ ψ)).ofLp
          (Fin.append u z) =
        ψ.ofLp z * (C.run (x₀ ∘ Fin.castAddEmb p)).ofLp u := by
    rw [heval]
    have hright : Fin.append u z ∘ Fin.natAddEmb m = z := funext fun i => Fin.append_right u z i
    have hleft : Fin.append u z ∘ Fin.castAddEmb p = u := funext fun i => Fin.append_left u z i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      embedState_apply, agreeOff_castAdd_glue_iff, hright, hleft, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let eqv : (Fin m → Bool) × (Fin p → Bool) ≃ (Fin (m + p) → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))
  have heqv_apply (uz : (Fin m → Bool) × (Fin p → Bool)) : eqv uz = Fin.append uz.1 uz.2 := by
    ext i
    refine Fin.addCases (fun k => ?_) (fun r => ?_) i
    · simp only [eqv, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
        finSumFinEquiv_symm_apply_castAdd, Equiv.refl_apply, Fin.append_left]
      rfl
    · simp only [eqv, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
        finSumFinEquiv_symm_apply_natAdd, Equiv.refl_apply, Fin.append_right]
      rfl
  have hacc (u : Fin m → Bool) (z : Fin p → Bool) :
      Fin.append u z ∈ accepting (m + p) ↔ u ∈ accepting m := by
    rw [mem_accepting (by omega), mem_accepting hm]
    have h0 : (⟨0, by omega⟩ : Fin (m + p)) = Fin.castAdd p ⟨0, hm⟩ := rfl
    rw [h0, Fin.append_left]
  have hfilter : ∀ {w : ℕ} (f : (Fin w → Bool) → ℝ),
      ∑ y ∈ accepting w, f y = ∑ y : Fin w → Bool, if y ∈ accepting w then f y else 0 := fun f => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [measureProb, measureProb, hfilter, hfilter, ← Equiv.sum_comp eqv]
  simp only [heqv_apply, hamp, hacc, Fintype.sum_prod_type, norm_mul, mul_pow]
  have hnorm : ∑ z : Fin p → Bool, ‖ψ.ofLp z‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [← Finset.sum_mul, hnorm, one_mul]
  · simp

private theorem exists_gate_prep {p : ℕ} (ψ : Qubits p) (hψ : ‖ψ‖ = 1) :
    ∃ U : Gate p, unitaryEquiv U (ket fun _ => false) = ψ := by
  let M : Matrix (Fin p → Bool) Unit ℂ := fun b _ => ψ.ofLp b
  have hM : M.conjTranspose * M = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    have hterm (b : Fin p → Bool) :
        M.conjTranspose () b * M b () = ((‖ψ.ofLp b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_apply]
      change (starRingEnd ℂ) (ψ.ofLp b) * ψ.ofLp b = _
      rw [RCLike.conj_mul]
      norm_cast
    simp only [hterm, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hψ, one_pow,
      Complex.ofReal_one]
  obtain ⟨U, hU, hcol⟩ :=
    Matrix.exists_unitary_extension M hM (j := fun _ => fun _ => false) fun _ _ _ => rfl
  refine ⟨⟨U, hU⟩, ?_⟩
  ext b
  simpa [unitaryEquiv_apply, Matrix.mulVec, dotProduct] using hcol b ()

private theorem place_place {k m N : ℕ} (e₁ : Fin k ↪ Fin m) (e₂ : Fin m ↪ Fin N) (U : Gate k) :
    place e₂ (place e₁ U) = place (e₁.trans e₂) U := by
  apply Subtype.ext
  ext y x
  have h := PlacedGate.matrix_mapWires e₂ (⟨k, U, e₁⟩ : PlacedGate m) y x
  change (place e₂ (place e₁ U) : Matrix _ _ ℂ) y x =
    (((⟨k, U, e₁⟩ : PlacedGate m).mapWires e₂).matrix : Matrix _ _ ℂ) y x
  rw [place_apply, h]
  exact if_congr (forall_congr' fun _ => imp_congr_left not_exists) rfl rfl

private theorem matrix_prep_turn_zero {m w p : ℕ}
    (pW : Fin (w + p) ↪ Fin (m + p))
    (hpW : (Fin.natAddEmb w).trans pW = Fin.natAddEmb m)
    (vTurn : List PhaseGateCode → Circuit m) (ft : List PhaseGateCode)
    (t0 : List PhaseGateCode) (rest : List (List PhaseGateCode))
    (s₀ : Fin (t0 :: rest).length → Gate (w + p)) (U : Gate p) :
    let Umsg : Gate (w + p) := place (Fin.natAddEmb w) U
    let s : Fin (t0 :: rest).length → Gate (w + p) :=
      fun j => if j.val = 0 then s₀ j * Umsg else s₀ j
    let build (st : Fin (t0 :: rest).length → Gate (w + p)) : Circuit (m + p) :=
      (List.ofFn fun i : Fin (t0 :: rest).length =>
        (vTurn (t0 :: rest)[i]).mapWires (Fin.castAddEmb p) ++ [⟨_, st i, pW⟩]).flatten ++
        (vTurn ft).mapWires (Fin.castAddEmb p)
    (build s).matrix = (build s₀).matrix * place (Fin.natAddEmb m) U := by
  intro Umsg s build
  have hdisj : ∀ a b, Fin.castAddEmb p a ≠ Fin.natAddEmb m b := fun a b h => by
    have hval := congrArg Fin.val h
    simp at hval
    omega
  have hcomm := Circuit.matrix_comm_mapWires_of_disjoint (Fin.castAddEmb p) (Fin.natAddEmb m)
    hdisj (vTurn t0) [⟨p, U, Function.Embedding.refl _⟩]
  have hplace : place pW Umsg = place (Fin.natAddEmb m) U := by rw [place_place, hpW]
  have hcomm' : ((vTurn t0).mapWires (Fin.castAddEmb p)).matrix * place (Fin.natAddEmb m) U =
      place (Fin.natAddEmb m) U * ((vTurn t0).mapWires (Fin.castAddEmb p)).matrix := by
    simpa [Circuit.mapWires_cons, Circuit.mapWires_nil, PlacedGate.mapWires,
      Function.Embedding.refl_trans, Circuit.matrix_cons, Circuit.matrix_nil, one_mul,
      PlacedGate.matrix] using hcomm
  have htail : (List.ofFn fun i : Fin rest.length =>
        (vTurn (t0 :: rest)[i.succ]).mapWires (Fin.castAddEmb p) ++ [⟨_, s i.succ, pW⟩]) =
      (List.ofFn fun i : Fin rest.length =>
        (vTurn (t0 :: rest)[i.succ]).mapWires (Fin.castAddEmb p) ++ [⟨_, s₀ i.succ, pW⟩]) :=
    congrArg List.ofFn (funext fun i => by simp [s])
  have ht0 : (t0 :: rest)[(0 : Fin (t0 :: rest).length)] = t0 := rfl
  simp only [build, List.ofFn_succ, ht0, List.flatten_cons, List.append_assoc, htail,
    Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix]
  simp only [s, Fin.val_zero, ↓reduceIte, map_mul, hplace]
  simp only [mul_assoc, ← hcomm']

private theorem exists_prep_of_turns {m w p : ℕ} (hm : 0 < m)
    (pW : Fin (w + p) ↪ Fin (m + p))
    (hpW : (Fin.natAddEmb w).trans pW = Fin.natAddEmb m)
    (vTurn : List PhaseGateCode → Circuit m) (ft : List PhaseGateCode)
    (ts : List (List PhaseGateCode)) (x₀ : Fin (m + p) → Bool)
    (hket : embedState (Fin.natAddEmb m) x₀ (ket fun _ => false) = ket x₀)
    (ψ : Qubits p) (hψ : ‖ψ‖ = 1) (s₀ : Fin ts.length → Gate (w + p)) :
    let build (st : Fin ts.length → Gate (w + p)) : Circuit (m + p) :=
      (List.ofFn fun i : Fin ts.length =>
        (vTurn ts[i]).mapWires (Fin.castAddEmb p) ++ [⟨_, st i, pW⟩]).flatten ++
        (vTurn ft).mapWires (Fin.castAddEmb p)
    ∃ s : Fin ts.length → Gate (w + p),
      measureProb ((build s₀).eval (embedState (Fin.natAddEmb m) x₀ ψ)) (accepting (m + p)) =
        measureProb ((build s).run x₀) (accepting (m + p)) := by
  intro build
  cases ts with
  | nil =>
    refine ⟨s₀, ?_⟩
    have hnil : build s₀ = (vTurn ft).mapWires (Fin.castAddEmb p) := rfl
    rw [hnil, Circuit.run, ← hket,
      measureProb_eval_castAdd_embedState hm (vTurn ft) x₀ ψ hψ,
      measureProb_eval_castAdd_embedState hm (vTurn ft) x₀ (ket fun _ => false) (norm_ket _)]
  | cons t0 rest =>
    obtain ⟨U, hU⟩ := exists_gate_prep ψ hψ
    let Umsg : Gate (w + p) := place (Fin.natAddEmb w) U
    let s : Fin (t0 :: rest).length → Gate (w + p) :=
      fun j => if j.val = 0 then s₀ j * Umsg else s₀ j
    refine ⟨s, ?_⟩
    have hmat := matrix_prep_turn_zero pW hpW vTurn ft t0 rest s₀ U
    have hrun : (build s).run x₀ = (build s₀).eval (embedState (Fin.natAddEmb m) x₀ ψ) := by
      rw [Circuit.run, Circuit.eval, hmat, unitaryEquiv_mul, ← hket, eval_place_embedState, hU]
      rfl
    rw [hrun]

private theorem exists_singleProver_strategy (V : UniformInteractiveVerifier) (x : List Bool)
    {p : ℕ} (state : Qubits (1 * p)) (hstate : ‖state‖ = 1)
    (strategy : (singleProver V).Strategy x.length p) :
    ∃ s : V.Strategy x.length p,
      (singleProver V).acceptProb x state strategy = V.acceptProb x s := by
  rw [acceptProb_singleProver]
  have hpW : (Fin.natAddEmb (V.messageWidth x.length)).trans (V.proverWires x.length p) =
      Fin.natAddEmb (V.privateWidth x.length + V.messageWidth x.length) := by
    ext i
    simp only [Function.Embedding.trans_apply, UniformInteractiveVerifier.proverWires,
      blockEmb_apply_val, Fin.natAddEmb_apply, Fin.val_natAdd]
    omega
  exact exists_prep_of_turns (by have := V.privateWidth_pos x.length; omega)
    (V.proverWires x.length p) hpW (Circuit.ofPhaseCodes _) (V.finalTurn x.length)
    (V.exchangeTurns x.length) (inputState _ x) (embedState_inputState_ket_false V x p)
    (castQubits (Nat.one_mul p) state) (by simpa using hstate) (fun j => strategy j 0)

end QIPInclusion

/-- **`QIP ⊆ QMIP` for promise problems**: a single-prover quantum interactive proof is a
one-prover quantum multiprover interactive proof with the same completeness and soundness
bounds [KobayashiMatsumoto2003, §3.2]. -/
theorem PromiseQIP_subset_PromiseQMIP {α : Type} {enc : α ↪ List Bool} :
    PromiseQIP enc ⊆ PromiseQMIP enc := by
  rintro X ⟨V, hyes, hno⟩
  refine ⟨singleProver V, fun a ha => ?_, fun a ha p state strategy hstate => ?_⟩
  · obtain ⟨p, s, hacc⟩ := hyes a ha
    refine ⟨p, ket (fun _ => false), fun j _ => s j, norm_ket _, ?_⟩
    rwa [acceptProb_singleProver_ket_false]
  · obtain ⟨s, hprob⟩ := exists_singleProver_strategy V (enc a) state hstate strategy
    rw [hprob]
    exact hno a ha p s

/-- **`QIP ⊆ QMIP`**: single-prover quantum interactive proofs are contained in entangled
quantum multiprover interactive proofs [KobayashiMatsumoto2003, §3.2]. -/
theorem QIP_subset_QMIP {α : Type} {enc : α ↪ List Bool} :
    QIP enc ⊆ QMIP enc :=
  fun _ hA => PromiseQIP_subset_PromiseQMIP hA

end Cslib.Complexity
