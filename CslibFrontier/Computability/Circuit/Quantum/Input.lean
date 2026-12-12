/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Parallel

/-!
# Quantum states embedded in larger input registers

`Cslib.Quantum.embedState` places a state on selected qubits of a larger register and fixes the
remaining qubits to a basis string. It is a linear isometry: superpositions and norms are preserved.
On a basis state it writes the basis string on the selected qubits. Any state is the corresponding
linear combination of those embedded basis states.

Running a circuit on the selected qubits commutes with this embedding
(`Cslib.Quantum.Circuit.eval_mapWires_embedState`), leaving the other qubits fixed.
Classical reversible circuits can move the embedded state by acting on each basis string
(`Cslib.Quantum.Circuit.eval_ofCodes_embedState`). Codes that avoid its qubits commute with writing
bits there (`Cslib.Quantum.GateCode.classicalRun_glue`). For a contiguous block following a
classical input, writing a basis string agrees with initializing the concatenated input word
(`Cslib.Quantum.glue_blockEmb_inputState`).

## Main definitions

* `Cslib.Quantum.embedState`: a state on selected qubits with a fixed basis string elsewhere.

## Main results

* `Cslib.Quantum.ofFn_inputState`: the input basis state is the input word padded with zeros.
* `Cslib.Quantum.embedState_ket`: embedding a basis state writes its bits on the selected qubits.
* `Cslib.Quantum.embedState_eq_sum`: the expansion in embedded basis states.
* `Cslib.Quantum.Circuit.eval_mapWires_embedState`: running a circuit on the selected qubits
  commutes with embedding its input state.
* `Cslib.Quantum.eval_place_embedState`: placing a gate on selected qubits commutes with
  embedding its input state.
* `Cslib.Quantum.Circuit.eval_ofCodes_embedState`: a classical circuit transports an embedded state
  according to its action on basis states.
* `Cslib.Quantum.GateCode.classicalRun_glue`: classical codes away from selected qubits commute
  with writing bits on them.
* `Cslib.Quantum.classicalRun_map_shift`: shifted classical gate codes act on their shifted block.
* `Cslib.Quantum.measureProb_disjoint_oracle_step`: single-query deferred-measurement Bernoulli
  mixture identity for a circuit on a disjoint block followed by a CNOT and a disjoint remainder.
* `Cslib.Quantum.glue_blockEmb_inputState`: initializing a block after the input concatenates words.
-/

public section

namespace Cslib.Quantum

open Finset

variable {ι : Type*} {p N : ℕ}

/-! ### Classical codes and glued bits -/

namespace GateCode

variable [Fintype ι]

/-- Bit `c` of `glue e z x`, off the qubits `e`, is bit `c` of `x`. -/
theorem readBit_glue_of_forall_ne (e : ι ↪ Fin N) (z : ι → Bool) (x : Fin N → Bool) {c : ℕ}
    (hc : ∀ i, (e i : ℕ) ≠ c) : readBit (glue e z x) c = readBit x c := by
  by_cases hcN : c < N
  · rw [readBit_of_lt _ hcN, readBit_of_lt _ hcN,
      glue_of_not _ _ _ fun i h => hc i (congrArg Fin.val h)]
  · rw [readBit_of_le _ (not_lt.mp hcN), readBit_of_le _ (not_lt.mp hcN)]

/-- **Classical codes that neither write nor read the qubits `e` commute with writing bits on
them.** -/
theorem classicalRun_glue {gs : List GateCode} (e : ι ↪ Fin N)
    (ht : ∀ g ∈ gs, ∀ i, (e i : ℕ) ≠ target g) (hc : ∀ g ∈ gs, ∀ i, (e i : ℕ) ∉ controls g)
    (z : ι → Bool) (x : Fin N → Bool) :
    classicalRun gs (glue e z x) = glue e z (classicalRun gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons,
      ← ih (fun g' hg' => ht g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    have hall : (controls g).all (readBit (glue e z x)) = (controls g).all (readBit x) := by
      refine Bool.eq_iff_iff.mpr ?_
      simp only [List.all_eq_true]
      refine forall₂_congr fun c hc' => ?_
      rw [readBit_glue_of_forall_ne e z x fun i h =>
        hc g (List.mem_cons_self ..) i (h ▸ hc')]
    refine funext_readBit fun c => ?_
    rw [readBit_classicalStep, hall]
    by_cases hce : ∃ i, (e i : ℕ) = c
    · obtain ⟨i, rfl⟩ := hce
      rw [readBit_fin, readBit_fin, glue_apply_emb, glue_apply_emb]
      simp [ht g (List.mem_cons_self ..) i]
    · push Not at hce
      rw [readBit_glue_of_forall_ne e z x hce, readBit_glue_of_forall_ne e z _ hce,
        readBit_classicalStep]

end GateCode

/-! ### States on part of a register -/

/-- The state `ψ` on the qubits `e` of an `N`-qubit register whose other qubits hold `x`. -/
@[expose]
noncomputable def embedState (e : Fin p ↪ Fin N) (x : Fin N → Bool) : Qubits p →ₗᵢ[ℂ] Qubits N where
  toFun ψ := WithLp.toLp 2 fun y => if AgreeOff e y x then ψ.ofLp (y ∘ e) else 0
  map_add' ψ φ := by
    ext y
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c ψ := by
    ext y
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    have h : ‖(WithLp.toLp 2 fun y => if AgreeOff e y x then ψ.ofLp (y ∘ e) else 0 :
        Qubits N)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [apply_ite (‖·‖ ^ 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact sum_agreeOff_comp e x fun z => ‖ψ.ofLp z‖ ^ 2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem embedState_apply (e : Fin p ↪ Fin N) (x : Fin N → Bool) (ψ : Qubits p)
    (y : Fin N → Bool) :
    (embedState e x ψ).ofLp y = if AgreeOff e y x then ψ.ofLp (y ∘ e) else 0 :=
  rfl

/-- On a basis state, the embedding writes the basis string on the qubits `e`. -/
@[simp] theorem embedState_ket (e : Fin p ↪ Fin N) (x : Fin N → Bool) (z : Fin p → Bool) :
    embedState e x (ket z) = ket (glue e z x) := by
  ext y
  rw [embedState_apply, ket_apply, ket_apply]
  by_cases hy : AgreeOff e y x
  · simp only [hy, ↓reduceIte]
    exact if_congr ⟨fun h => h ▸ (glue_comp_of_agreeOff hy).symm,
      fun h => h.symm ▸ glue_comp e z x⟩ rfl rfl
  · simp only [hy, ↓reduceIte]
    exact (ite_eq_right_iff.mpr fun h : y = glue e z x => (hy (h ▸ agreeOff_glue e z x)).elim).symm

theorem embedState_eq_sum (e : Fin p ↪ Fin N) (x : Fin N → Bool) (ψ : Qubits p) :
    embedState e x ψ = ∑ z, ψ.ofLp z • ket (glue e z x) := by
  conv_lhs => rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul, embedState_ket]

/-- Summing against an embedded state collapses the `N`-qubit sum to the `p`-qubit register via
`glue e · x`. -/
theorem sum_mul_embedState (e : Fin p ↪ Fin N) (x : Fin N → Bool) (ψ : Qubits p)
    (f : (Fin N → Bool) → ℂ) :
    ∑ z : Fin N → Bool, f z * (embedState e x ψ).ofLp z =
      ∑ z : Fin p → Bool, f (glue e z x) * ψ.ofLp z := by
  calc ∑ z : Fin N → Bool, f z * (embedState e x ψ).ofLp z
      = ∑ z : Fin N → Bool,
          if AgreeOff e z x then f (glue e (z ∘ e) x) * ψ.ofLp (z ∘ e) else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [embedState_apply]
        split_ifs with hz
        · rw [glue_comp_of_agreeOff hz]
        · exact mul_zero _
    _ = ∑ z : Fin p → Bool, f (glue e z x) * ψ.ofLp z :=
        sum_agreeOff_comp e x fun z => f (glue e z x) * ψ.ofLp z

/-- Running a circuit on selected qubits commutes with embedding its input state; the other
qubits retain their fixed basis string. -/
theorem Circuit.eval_mapWires_embedState (C : Circuit p) (e : Fin p ↪ Fin N)
    (x : Fin N → Bool) (ψ : Qubits p) :
    (Circuit.mapWires e C).eval (embedState e x ψ) = embedState e x (C.eval ψ) := by
  rw [← sum_smul_ket ψ]
  simp only [map_sum, map_smul, embedState_ket]
  refine Finset.sum_congr rfl fun z _ => congrArg (ψ.ofLp z • ·) ?_
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, embedState_apply,
    Circuit.eval_ket_apply, glue_comp]
  exact if_congr ⟨(·.trans (agreeOff_glue e z x)), (·.trans (agreeOff_glue e z x).symm)⟩ rfl rfl

/-- Placing a gate `G : Gate n` on wires `e : Fin n ↪ Fin W` commutes with `embedState e s`. -/
theorem eval_place_embedState {n W : ℕ} (e : Fin n ↪ Fin W) (G : Gate n)
    (s : Fin W → Bool) (ψ : Qubits n) :
    unitaryEquiv (place e G) (embedState e s ψ) = embedState e s (unitaryEquiv G ψ) := by
  have h := Circuit.eval_mapWires_embedState [⟨n, G, Function.Embedding.refl _⟩] e s ψ
  have hG : place (Function.Embedding.refl (Fin n)) G = G := Subtype.ext <| by
    ext y x
    rw [place_apply, ite_eq_left (fun j hj => (hj ⟨j, rfl⟩).elim)]
    rfl
  simpa only [Circuit.mapWires_cons, Circuit.mapWires_nil, PlacedGate.mapWires,
    Function.Embedding.refl_trans, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
    PlacedGate.matrix, hG] using h

/-- A classical circuit mapping `|glue e z x⟩` to `|glue e' z x'⟩` for every `z` maps the state
`ψ` on the qubits `e` to `ψ` on the qubits `e'`. -/
theorem Circuit.eval_ofCodes_embedState {gs : List GateCode} (h : GateCode.IsClassical N gs)
    (e e' : Fin p ↪ Fin N) (x x' : Fin N → Bool)
    (hrun : ∀ z, GateCode.classicalRun gs (glue e z x) = glue e' z x') (ψ : Qubits p) :
    Circuit.eval (Circuit.ofCodes N gs) (embedState e x ψ) = embedState e' x' ψ := by
  rw [embedState_eq_sum, embedState_eq_sum, map_sum]
  simp only [map_smul, Circuit.eval_ofCodes_ket h, hrun]

/-- The first `n` qubits of a register hold `x` and the next `p` hold `z`: writing `z` on the block
after the input is the input state of `x ++ z`. -/
theorem glue_blockEmb_inputState {n m : ℕ} (h : n + p ≤ m) (x : List Bool) (hx : x.length = n)
    (z : Fin p → Bool) :
    glue (blockEmb n h) z (inputState m x) = inputState m (x ++ List.ofFn z) := by
  funext q
  by_cases hq : ∃ i, blockEmb n h i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb, inputState, blockEmb_apply_val, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    simp [hx]
  · push Not at hq
    rw [glue_of_not _ _ _ hq, inputState, inputState, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD]
    by_cases hqn : (q : ℕ) < n
    · rw [List.getElem?_append_left (by omega)]
    · have : n + p ≤ q := by
        by_contra hlt
        exact hq ⟨q - n, by omega⟩ (Fin.ext (by simp; omega))
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

variable {m : ℕ}

/-- The input basis state as a bit string: the input word padded with zeros. -/
theorem ofFn_inputState {x : List Bool} (hx : x.length ≤ m) :
    List.ofFn (inputState m x) = x ++ List.replicate (m - x.length) false := by
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp only [List.getElem_ofFn, inputState, List.getElem_append, List.getElem_replicate]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-! ### Shifted classical runs and deferred-measurement decoherence -/

/-- **Shifted classical gate codes act on the shifted block `o .. o + W' - 1` and leave outside
wires unchanged.** -/
theorem classicalRun_map_shift {W' W o : ℕ} (h : o + W' ≤ W) {gs : List GateCode}
    (hgs : GateCode.IsClassical W' gs) (Y : Fin W → Bool) :
    GateCode.classicalRun (gs.map (GateCode.shift o)) Y =
      glue (blockEmb o h) (GateCode.classicalRun gs (Y ∘ blockEmb o h)) Y := by
  have hcl : GateCode.IsClassical W (gs.map (GateCode.shift o)) := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hgs g₀ hg₀).1, (hgs g₀ hg₀).2.shift h⟩
  have hket : ket (GateCode.classicalRun (gs.map (GateCode.shift o)) Y) =
      ket (glue (blockEmb o h) (GateCode.classicalRun gs (Y ∘ blockEmb o h)) Y) := by
    rw [← Circuit.eval_ofCodes_ket hcl, Circuit.ofCodes_map_shift h (fun g hg => (hgs g hg).2)]
    conv_lhs => rw [← glue_self (blockEmb o h) Y]
    rw [← embedState_ket, Circuit.eval_mapWires_embedState, Circuit.eval_ofCodes_ket hgs,
      embedState_ket]
  by_contra hne
  have h0 := congrArg (fun ψ : Qubits W =>
    ψ.ofLp (GateCode.classicalRun (gs.map (GateCode.shift o)) Y)) hket
  simp only [ket_apply, ↓reduceIte, hne, one_ne_zero] at h0

/-- Fiber-sum Bernoulli mixture identity for a disjoint circuit `rest` acting after a unit local
state `φ` on `o .. o + m - 1` (`0 < o`) entangled with branch basis strings `XT`, `XF` agreeing
with `X` on the block. -/
private theorem measureProb_disjoint_bernoulli {o : ℕ} (hm : 0 < m) (ho0 : 0 < o)
    (ho : o + m ≤ N) {rest : List GateCode}
    (hrest_disj : ∀ g ∈ rest, ∀ q ∈ g.qubits, q < o ∨ o + m ≤ q)
    (X XT XF : Fin N → Bool) (hXT : XT ∘ blockEmb o ho = X ∘ blockEmb o ho)
    (hXF : XF ∘ blockEmb o ho = X ∘ blockEmb o ho) (φ : Qubits m) (hφ : ‖φ‖ = 1) :
    measureProb (Circuit.eval (Circuit.ofCodes N rest)
        (∑ u : Fin m → Bool, φ.ofLp u •
          ket (glue (blockEmb o ho) u (if u ⟨0, hm⟩ then XT else XF)))) (accepting N) =
      measureProb φ (accepting m) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket XT)) (accepting N) +
      (1 - measureProb φ (accepting m)) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket XF)) (accepting N) := by
  have hrest_inv := Circuit.eval_ofCodes_glue_of_disjoint ho hrest_disj
  set e := blockEmb o ho
  set Ψ := Circuit.eval (Circuit.ofCodes N rest)
    (∑ u : Fin m → Bool, φ.ofLp u • ket (glue e u (if u ⟨0, hm⟩ then XT else XF)))
  set ψT := Circuit.eval (Circuit.ofCodes N rest) (ket XT)
  set ψF := Circuit.eval (Circuit.ofCodes N rest) (ket XF)
  have hamp (Y : Fin N → Bool) :
      Ψ.ofLp Y = φ.ofLp (Y ∘ e) * (if (Y ∘ e) ⟨0, hm⟩ then ψT else ψF).ofLp (glue e (X ∘ e) Y) := by
    dsimp only [Ψ]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hrest_inv, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    cases (Y ∘ e) ⟨0, hm⟩ <;> simp [ψT, ψF, hXT, hXF]
  have hzero (b : Bool) (W : Fin N → Bool) (hW : W ∘ e ≠ X ∘ e) :
      (if b then ψT else ψF).ofLp W = 0 := by
    cases b
    · have h := hrest_inv (X ∘ e) XF W
      rwa [← hXF, glue_self, hXF, ite_eq_right hW] at h
    · have h := hrest_inv (X ∘ e) XT W
      rwa [← hXT, glue_self, hXT, ite_eq_right hW] at h
  have hacc_off {Y W : Fin N → Bool} (h : AgreeOff e Y W) : Y ∈ accepting N ↔ W ∈ accepting N := by
    rw [mem_accepting (by omega), mem_accepting (by omega),
      h ⟨0, by omega⟩ fun i hi => by have := congrArg Fin.val hi; simp [e] at this; omega]
  have hfib (W : Fin N → Bool) (hW : W ∈ accepting N) :
      ∑ Y ∈ (accepting N).filter (fun Y => glue e (X ∘ e) Y = W), ‖Ψ.ofLp Y‖ ^ 2 =
      ∑ u : Fin m → Bool, ‖φ.ofLp u‖ ^ 2 * ‖(if u ⟨0, hm⟩ then ψT else ψF).ofLp W‖ ^ 2 := by
    by_cases hWX : W ∘ e = X ∘ e
    · have hset : (accepting N).filter (fun Y => glue e (X ∘ e) Y = W) =
          univ.filter (fun Y => AgreeOff e Y W) := by
        ext Y
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨_, h⟩ => h ▸ (agreeOff_glue e _ Y).symm, fun hA => ⟨(hacc_off hA).mpr hW, ?_⟩⟩
        exact funext fun q => if hq : ∃ i, e i = q then by
            obtain ⟨i, rfl⟩ := hq
            exact (glue_apply_emb e (X ∘ e) Y i).trans (congrFun hWX i).symm
          else (glue_of_not e _ _ (forall_not_of_not_exists hq)).trans
            (hA q (forall_not_of_not_exists hq))
      rw [hset, sum_filter]
      refine (sum_congr rfl fun Y _ => ?_).trans (sum_agreeOff_comp e W _)
      by_cases hA : AgreeOff e Y W
      · have hgl : glue e (X ∘ e) Y = W :=
          (mem_filter.mp ((Finset.ext_iff.mp hset Y).mpr (mem_filter.mpr ⟨mem_univ _, hA⟩))).2
        simp [hA, hamp Y, hgl, mul_pow]
      · simp [hA]
    · have h0 : ∀ Y ∈ (accepting N).filter (fun Y => glue e (X ∘ e) Y = W), ‖Ψ.ofLp Y‖ ^ 2 = 0 :=
        fun Y hY => False.elim (hWX (by rw [← (mem_filter.mp hY).2, glue_comp]))
      simp [sum_eq_zero h0, hzero _ W hWX]
  rw [measureProb, ← sum_fiberwise_of_maps_to (g := fun Y => glue e (X ∘ e) Y) (t := accepting N)
    (fun Y hY => (hacc_off (agreeOff_glue e _ Y).symm).mp hY), sum_congr rfl hfib, sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_filter_add_sum_filter_not univ (fun u : Fin m → Bool => u ∈ accepting m)]
  have hpart (b : Bool) (S : Finset (Fin m → Bool)) (hS : ∀ u ∈ S, u ⟨0, hm⟩ = b) :
      ∑ u ∈ S, ‖φ.ofLp u‖ ^ 2 *
          ∑ W ∈ accepting N, ‖(if u ⟨0, hm⟩ then ψT else ψF).ofLp W‖ ^ 2 =
        measureProb φ S * measureProb (if b then ψT else ψF) (accepting N) := by
    rw [measureProb, measureProb, sum_mul]
    exact sum_congr rfl fun u hu => by rw [hS u hu]
  rw [hpart true _ (fun u hu => (mem_accepting hm).mp (mem_filter.mp hu).2),
    hpart false _ (fun u hu =>
      Bool.eq_false_iff.mpr (mt (mem_accepting hm).mpr (mem_filter.mp hu).2)),
    filter_mem_eq_inter, univ_inter,
    show univ.filter (· ∉ accepting m) = (accepting m)ᶜ by ext u; simp,
    measureProb_compl, hφ, one_pow]
  simp only [↓reduceIte, Bool.false_eq_true]

/-- **Single-query deferred-measurement decoherence identity**: running a well-formed circuit `gs`
on a disjoint block `o .. o + m - 1`, copying its answer qubit `o` into a fresh `|0⟩` wire `dst`
via CNOT, and running a subsequent circuit `rest` that never touches `o .. o + m - 1` yields the
exact Bernoulli mixture `p * P(rest | dst = true) + (1 - p) * P(rest | dst = false)`. -/
theorem measureProb_disjoint_oracle_step {o dst : ℕ} {gs rest : List GateCode}
    (hm : 0 < m) (ho0 : 0 < o) (ho : o + m ≤ N) (hdst : dst < N)
    (hgs : ∀ g ∈ gs, g.WellFormed m)
    (hrest_disj : ∀ g ∈ rest, ∀ q ∈ g.qubits, q < o ∨ o + m ≤ q)
    (X : Fin N → Bool) (hXdst : X ⟨dst, hdst⟩ = false) :
    measureProb (Circuit.eval (Circuit.ofCodes N
        (gs.map (GateCode.shift o) ++ (false, dst, [o]) :: rest)) (ket X)) (accepting N) =
      measureProb (Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)) (accepting m) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest)
          (ket (Function.update X ⟨dst, hdst⟩ true))) (accepting N) +
      (1 - measureProb (Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)) (accepting m)) *
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (accepting N) := by
  rw [show gs.map (GateCode.shift o) ++ (false, dst, [o]) :: rest =
      gs.map (GateCode.shift o) ++ [(false, dst, [o])] ++ rest by simp,
    Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.ofCodes_map_shift ho hgs]
  set φ_out : Qubits m := Circuit.run (Circuit.ofCodes m gs) (X ∘ blockEmb o ho)
  have hrun : Circuit.eval ((Circuit.ofCodes m gs).mapWires (blockEmb o ho)) (ket X) =
      embedState (blockEmb o ho) X φ_out := by
    conv_lhs => rw [← glue_self (blockEmb o ho) X]
    rw [← embedState_ket, Circuit.eval_mapWires_embedState]
    rfl
  rw [hrun]
  by_cases hdst_in : o ≤ dst ∧ dst < o + m
  · have hcnot_map : Circuit.ofCodes N [(false, dst, [o])] =
        (Circuit.ofCodes m [(false, dst - o, [0])]).mapWires (blockEmb o ho) := by
      by_cases hEq : dst = o
      · subst hEq
        simp [Circuit.ofCodes, GateCode.toPlacedGate?, Circuit.mapWires]
      · have hsh : GateCode.shift o (false, dst - o, [0]) = (false, dst, [o]) := by
          simp [GateCode.shift, GateCode.relabel, Nat.sub_add_cancel hdst_in.1]
        simpa [hsh] using Circuit.ofCodes_map_shift ho (gs := [(false, dst - o, [0])])
          (by simpa using GateCode.wellFormed_cnot (by omega) hm (by omega))
    have hconst (φ : Qubits m) (hφ : ‖φ‖ = 1) :
        measureProb (Circuit.eval (Circuit.ofCodes N rest) (embedState (blockEmb o ho) X φ))
            (accepting N) =
          measureProb (Circuit.eval (Circuit.ofCodes N rest) (ket X)) (accepting N) := by
      have h := measureProb_disjoint_bernoulli hm ho0 ho hrest_disj X X X rfl rfl φ hφ
      simp only [ite_self, ← embedState_eq_sum, ← add_mul, add_sub_cancel, one_mul] at h
      exact h
    have hR : ket (Function.update X ⟨dst, hdst⟩ true) =
        embedState (blockEmb o ho) X
          (ket (Function.update X ⟨dst, hdst⟩ true ∘ blockEmb o ho)) := by
      rw [embedState_ket]
      congr 1
      refine (glue_comp_of_agreeOff fun j hj => Function.update_of_ne (fun h => ?_) _ _).symm
      exact hj ⟨dst - o, by omega⟩ (Fin.ext (by simp [h, Nat.sub_add_cancel hdst_in.1]))
    rw [hcnot_map, Circuit.eval_mapWires_embedState,
      hconst _ (by rw [LinearIsometryEquiv.norm_map, Circuit.norm_run]),
      hR, hconst _ (norm_ket _), ← add_mul, add_sub_cancel, one_mul]
  · have hne_dst : ∀ i : Fin m, blockEmb o ho i ≠ ⟨dst, hdst⟩ := fun i h =>
      hdst_in (by have := congrArg Fin.val h; simp at this; omega)
    have hcnot_cl : GateCode.IsClassical N [(false, dst, [o])] := fun g hg => by
      rw [List.mem_singleton.mp hg]
      exact ⟨rfl, GateCode.wellFormed_cnot hdst (by omega) (by omega)⟩
    have hcnot_u (u : Fin m → Bool) :
        Circuit.eval (Circuit.ofCodes N [(false, dst, [o])]) (ket (glue (blockEmb o ho) u X)) =
          ket (glue (blockEmb o ho) u
            (if u ⟨0, hm⟩ then Function.update X ⟨dst, hdst⟩ true else X)) := by
      rw [Circuit.eval_ofCodes_ket hcnot_cl]
      congr 1
      have hread_o : readBit (glue (blockEmb o ho) u X) o = u ⟨0, hm⟩ := by
        rw [readBit_of_lt _ (by omega), show (⟨o, by omega⟩ : Fin N) = blockEmb o ho ⟨0, hm⟩ from
          Fin.ext (by simp), glue_apply_emb]
      rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
      simp only [GateCode.classicalStep, GateCode.target_mk, GateCode.controls_mk, hdst,
        ↓reduceDIte, List.all_cons, List.all_nil, Bool.and_true, hread_o,
        glue_of_not _ _ _ hne_dst, hXdst, Bool.false_xor, glue_update_of_not _ _ _ hne_dst]
      cases u ⟨0, hm⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Function.update_eq_self_iff.mpr hXdst.symm]
      · rfl
    rw [embedState_eq_sum, map_sum]
    simp only [map_smul, hcnot_u]
    exact measureProb_disjoint_bernoulli hm ho0 ho hrest_disj X
      (Function.update X ⟨dst, hdst⟩ true) X
      (funext fun i => Function.update_of_ne (hne_dst i) _ _) rfl φ_out (Circuit.norm_run _ _)

end Cslib.Quantum
