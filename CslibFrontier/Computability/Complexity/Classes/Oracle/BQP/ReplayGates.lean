/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Reversible wire-routing and single-bit oracle query lemmas

Shared classical gate-list lemmas used by the `BPP^A ⊆ BQP^A` replay compiler and the uniform
quantum oracle circuit for Simon's problem:

* shifting a classical gate list by `o` acts inside `blockEmb o _` while leaving outside qubits
  untouched;
* moving a classical input block to a fresh offset, copying compiled Boolean circuit outputs into
  the prefix query register, and compiling a 1-output Boolean circuit into qubit `0`;
* commuting classical runs with disjoint single-wire updates and two-CNOT wire moves;
* evaluating a single-bit coherent `.query` on a computational basis ket whose response wire is
  initialized to `false`.

## Main definitions

* `Cslib.Quantum.moveInputCodes`: CNOT sequence moving `1 .. ℓ` to `xBase .. xBase + ℓ - 1` and
  zeroing `1 .. ℓ`.
* `Cslib.Quantum.copyQueryCodes`: CNOT sequence copying compiled Boolean outputs into `0 .. Q - 1`.
* `Cslib.Quantum.compileBoolBitCodes`: reversible evaluation of a 1-output Boolean circuit at
  offset `xBase` copying output bit `0` to qubit `0`.

## Main results

* `Cslib.Quantum.classicalRun_map_shift`: shifted classical gate codes act on `blockEmb o _`.
* `Cslib.Quantum.classicalRun_update_of_disjoint`: classical runs commute with untouched wire
  updates.
* `Cslib.Quantum.classicalRun_moveBit`: two-CNOT wire move between two zeroed wires.
* `Cslib.Quantum.classicalRun_moveInputCodes`: basis-state action of `moveInputCodes`.
* `Cslib.Quantum.readBit_classicalRun_copyQueryCodes`: basis-state action of `copyQueryCodes`.
* `Cslib.Quantum.mem_accepting_classicalRun_compileBoolBitCodes`: acceptance characterization of
  `compileBoolBitCodes`.
* `Cslib.Quantum.eval_query_ket_of_response_false`: basis-state action of `.query` when the
  response qubit starts at `false`.
-/

public section

namespace Cslib.Quantum

open GateCode

theorem isClassical_map_shift {W' W o : ℕ} {gs : List GateCode} (h : o + W' ≤ W)
    (hgs : IsClassical W' gs) : IsClassical W (gs.map (GateCode.shift o)) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  obtain ⟨h₁, h₂⟩ := hgs g₀ hg₀
  exact ⟨h₁, h₂.shift h⟩

private theorem classicalStep_shift {W' W o : ℕ} (h : o + W' ≤ W) {g : GateCode}
    (hg₁ : g.1 = false) (hg₂ : GateCode.WellFormed W' g) (Y : Fin W → Bool) :
    classicalStep (g.shift o) Y =
      glue (blockEmb o h) (classicalStep g (Y ∘ blockEmb o h)) Y := by
  obtain ⟨b, t, cs⟩ := g
  subst hg₁
  have ht : t < W' := hg₂.2.2 t List.mem_cons_self
  have hcs : ∀ c ∈ cs, c < W' := fun c hc => hg₂.2.2 c (List.mem_cons_of_mem _ hc)
  have hall : (cs.map (· + o)).all (readBit Y) = cs.all (readBit (Y ∘ blockEmb o h)) := by
    clear hg₂
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hcW' : c < W' := hcs c List.mem_cons_self
      simp only [List.map_cons, List.all_cons,
        ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]
      rw [readBit_of_lt _ hcW', Function.comp_apply,
        ← readBit_fin Y (blockEmb o h ⟨c, hcW'⟩), blockEmb_apply_val, add_comm]
  refine funext_readBit fun q => ?_
  rw [readBit_classicalStep]
  have ht_eq : target (GateCode.shift o (false, t, cs)) = t + o := rfl
  have hc_eq : controls (GateCode.shift o (false, t, cs)) = cs.map (· + o) := rfl
  simp only [ht_eq, hc_eq]
  rw [hall]
  by_cases hq : o ≤ q ∧ q < o + W'
  · have hqW : q < W := by omega
    rw [readBit_of_lt (glue _ _ _) hqW, glue_blockEmb_apply h, dite_eq_left hq]
    dsimp only
    rw [← readBit_of_lt (classicalStep _ _) (by omega), readBit_classicalStep,
      readBit_of_lt (Y ∘ _) (by omega), Function.comp_apply,
      ← readBit_fin Y (blockEmb o h ⟨q - o, by omega⟩), blockEmb_apply_val]
    dsimp only [target_mk, controls_mk]
    have heq : (q = t + o ∧ t + o < W) ↔ (q - o = t ∧ t < W') := by omega
    rw [decide_eq_decide.mpr heq, show q - o + o = q by omega]
  · have hne : ¬(q = t + o ∧ t + o < W) := by omega
    rw [decide_eq_false hne, Bool.false_and, Bool.xor_false]
    by_cases hqW : q < W
    · rw [readBit_of_lt (glue _ _ _) hqW, glue_blockEmb_apply h, dite_eq_right hq,
        readBit_of_lt Y hqW]
    · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]

/-- **Shifted classical gate codes act on the shifted block `o .. o + W' - 1` and leave outside
wires unchanged.** -/
theorem classicalRun_map_shift {W' W o : ℕ} (h : o + W' ≤ W) {gs : List GateCode}
    (hgs : IsClassical W' gs) (Y : Fin W → Bool) :
    classicalRun (gs.map (GateCode.shift o)) Y =
      glue (blockEmb o h) (classicalRun gs (Y ∘ blockEmb o h)) Y := by
  induction gs generalizing Y with
  | nil =>
    symm
    exact glue_comp_of_agreeOff (.refl _ Y)
  | cons g gs ih =>
    obtain ⟨⟨h₁, h₂⟩, hgs'⟩ := IsClassical.cons.mp hgs
    simp only [List.map_cons, classicalRun_cons]
    rw [classicalStep_shift h h₁ h₂ Y, ih hgs', glue_comp]
    funext i
    by_cases hi : o ≤ (i : ℕ) ∧ (i : ℕ) < o + W'
    · rw [glue_blockEmb_apply h, dite_eq_left hi, glue_blockEmb_apply h, dite_eq_left hi]
    · rw [glue_blockEmb_apply h, dite_eq_right hi, glue_blockEmb_apply h, dite_eq_right hi,
        glue_blockEmb_apply h, dite_eq_right hi]

/-- Classical gate codes that neither target nor read wire `q` commute with updating wire `q`. -/
theorem classicalRun_update_of_disjoint {W : ℕ} {gs : List GateCode} {q : ℕ} (hq : q < W)
    (ht : ∀ g ∈ gs, target g ≠ q) (hc : ∀ g ∈ gs, q ∉ controls g)
    (Z : Fin W → Bool) (bit : Bool) :
    classicalRun gs (Function.update Z ⟨q, hq⟩ bit) =
      Function.update (classicalRun gs Z) ⟨q, hq⟩ bit := by
  let eQ : Fin 1 ↪ Fin W := ⟨fun _ => ⟨q, hq⟩, fun i j _ => Subsingleton.elim i j⟩
  have hupd (X : Fin W → Bool) : Function.update X ⟨q, hq⟩ bit = glue eQ (fun _ => bit) X := by
    funext i
    by_cases hi : i = ⟨q, hq⟩
    · subst hi
      rw [Function.update_self]
      exact (glue_apply_emb eQ (fun _ => bit) X 0).symm
    · rw [Function.update_of_ne hi, glue_of_not eQ _ X]
      intro j hj
      exact hi (by rw [← hj, Subsingleton.elim j 0]; rfl)
  rw [hupd Z, hupd (classicalRun gs Z)]
  exact classicalRun_glue eQ (fun g hg _ => (ht g hg).symm) (fun g hg _ => hc g hg)
    (fun _ => bit) Z

/-- Two-CNOT wire move: when `dst` and `src` are distinct and initially `false` in `Y`,
running `[(false, dst, [src]), (false, src, [dst])]` after placing `b` on `src` moves `b`
onto `dst` and restores `src` to `false`. -/
theorem classicalRun_moveBit {W dst src : ℕ} (hne : dst ≠ src) (hdst : dst < W) (hsrc : src < W)
    {Y : Fin W → Bool} (hdst0 : readBit Y dst = false) (hsrc0 : readBit Y src = false)
    (b : Bool) :
    classicalRun [(false, dst, [src]), (false, src, [dst])]
      (Function.update Y ⟨src, hsrc⟩ b) =
      Function.update Y ⟨dst, hdst⟩ b := by
  set Y' := Function.update Y ⟨src, hsrc⟩ b
  have hY' (u : ℕ) : readBit Y' u = if u = src then b else readBit Y u := by
    by_cases hu : u = src
    · subst u
      rw [ite_eq_left rfl, readBit_of_lt Y' hsrc]
      exact Function.update_self _ _ _
    · rw [ite_eq_right hu]
      by_cases huW : u < W
      · rw [readBit_of_lt Y' huW, readBit_of_lt Y huW]
        exact Function.update_of_ne (show (⟨u, huW⟩ : Fin W) ≠ ⟨src, hsrc⟩ from Fin.ne_of_val_ne hu)
          b Y
      · rw [readBit_of_le Y' (not_lt.mp huW), readBit_of_le Y (not_lt.mp huW)]
  set Z₁ := classicalStep (false, dst, [src]) Y'
  have hZ₁ (u : ℕ) : readBit Z₁ u = if u = dst then b else readBit Y' u := by
    rw [readBit_classicalStep]
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hY' src,
      ↓reduceIte]
    by_cases hu : u = dst
    · subst u
      rw [ite_eq_left rfl, decide_eq_true ⟨rfl, hdst⟩, Bool.true_and, hY' dst, ite_eq_right hne,
        hdst0, Bool.false_xor]
    · rw [ite_eq_right hu, decide_eq_false fun h => hu h.1, Bool.false_and, Bool.xor_false]
  refine funext_readBit fun p => ?_
  change readBit (classicalStep (false, src, [dst]) Z₁) p = _
  rw [readBit_classicalStep]
  simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hZ₁ dst,
    ↓reduceIte]
  by_cases hp_dst : p = dst
  · subst p
    rw [hZ₁ dst, ite_eq_left rfl, decide_eq_false fun h => hne h.1, Bool.false_and, Bool.xor_false,
      readBit_of_lt _ hdst, Function.update_self]
  · by_cases hp_src : p = src
    · subst p
      have hne' : (⟨src, hsrc⟩ : Fin W) ≠ ⟨dst, hdst⟩ := Fin.ne_of_val_ne hne.symm
      rw [hZ₁ src, ite_eq_right hne.symm, hY' src, ite_eq_left rfl, decide_eq_true ⟨rfl, hsrc⟩,
        Bool.true_and, Bool.xor_self, readBit_of_lt _ hsrc, Function.update_of_ne hne',
        ← readBit_of_lt Y hsrc, hsrc0]
    · rw [hZ₁ p, ite_eq_right hp_dst, hY' p, ite_eq_right hp_src,
        decide_eq_false fun h => hp_src h.1, Bool.false_and, Bool.xor_false]
      by_cases hpW : p < W
      · have hne' : (⟨p, hpW⟩ : Fin W) ≠ ⟨dst, hdst⟩ := Fin.ne_of_val_ne hp_dst
        rw [readBit_of_lt Y hpW, readBit_of_lt _ hpW, Function.update_of_ne hne']
      · rw [readBit_of_le Y (not_lt.mp hpW), readBit_of_le _ (not_lt.mp hpW)]

/-- Action of a disjoint parallel CNOT block XORing `src .. src + ℓ - 1` into
`dst .. dst + ℓ - 1`. -/
private theorem readBit_classicalRun_cnotBlock {W dst src ℓ : ℕ}
    (hdisj : src + ℓ ≤ dst ∨ dst + ℓ ≤ src) (hdst : dst + ℓ ≤ W) (Y : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun ((List.range ℓ).map fun i => (false, dst + i, [src + i])) Y) p =
      if dst ≤ p ∧ p < dst + ℓ then
        readBit Y p ^^ readBit Y (src + (p - dst))
      else readBit Y p := by
  set cs := (List.range ℓ).map fun i => ((false, dst + i, [src + i]) : GateCode)
  have hlt (g : GateCode) (hg : g ∈ cs) : target g < W := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    dsimp only [target_mk]
    omega
  have hnd : (cs.map target).Nodup := by
    rw [List.map_map]
    simpa only [Function.comp_def, target_mk] using
      List.nodup_range.map fun _ _ h => Nat.add_left_cancel h
  have hrd (g : GateCode) (hg : g ∈ cs) (g' : GateCode) (hg' : g' ∈ cs) :
      target g ∉ controls g' := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    simp only [target_mk, controls_mk, List.mem_singleton]
    omega
  by_cases hp : dst ≤ p ∧ p < dst + ℓ
  · have hg : ((false, dst + (p - dst), [src + (p - dst)]) : GateCode) ∈ cs :=
      List.mem_map.mpr ⟨p - dst, List.mem_range.mpr (by omega), rfl⟩
    have hr := readBit_classicalRun_of_mem hlt hnd hrd Y hg
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true,
      show dst + (p - dst) = p by omega] at hr
    rw [hr, ite_eq_left hp]
  · have hne : ∀ g ∈ cs, target g ≠ p := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hi
      dsimp only [target_mk]
      omega
    rw [readBit_classicalRun_of_forall_ne hne, ite_eq_right hp]

/-- Move input word `x` from wires `1 .. ℓ` into `xBase .. xBase + ℓ - 1` and zero `1 .. ℓ`. -/
@[expose] def moveInputCodes (xBase ℓ : ℕ) : List GateCode :=
  ((List.range ℓ).map fun i => (false, xBase + i, [1 + i])) ++
    ((List.range ℓ).map fun i => (false, 1 + i, [xBase + i]))

theorem isClassical_moveInputCodes {W xBase ℓ : ℕ} (h1 : ℓ + 1 ≤ xBase)
    (h2 : xBase + ℓ ≤ W) : IsClassical W (moveInputCodes xBase ℓ) := by
  refine IsClassical.append.mpr ⟨fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hi
    exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

/-- **Moving the input block places `x` at `xBase .. xBase + ℓ - 1` and zeroes all other wires.** -/
theorem classicalRun_moveInputCodes {W xBase ℓ : ℕ} (h1 : ℓ + 1 ≤ xBase)
    (h2 : xBase + ℓ ≤ W) {x : List Bool} (hx : x.length = ℓ) (p : ℕ) :
    readBit (classicalRun (moveInputCodes xBase ℓ) (inputState W (false :: x))) p =
      if xBase ≤ p ∧ p < xBase + ℓ then x.getD (p - xBase) false else false := by
  set X₀ := inputState W (false :: x)
  have hX₀_low (i : ℕ) (hi : i < ℓ) : readBit X₀ (1 + i) = x.getD i false := by
    rw [readBit_inputState (by simp [hx]; omega) (1 + i)]
    simp [Nat.add_comm 1 i]
  have hX₀_zero (q : ℕ) (hq : q = 0 ∨ ℓ + 1 ≤ q) : readBit X₀ q = false := by
    rcases hq with rfl | hq
    · rw [readBit_inputState (by simp [hx]; omega) 0]
      rfl
    · exact readBit_inputState_of_le (by simp [hx]; omega)
  set X₁ := classicalRun ((List.range ℓ).map fun i => (false, xBase + i, [1 + i])) X₀
  have hX₁ (q : ℕ) : readBit X₁ q =
      if 1 ≤ q ∧ q < 1 + ℓ then x.getD (q - 1) false
      else if xBase ≤ q ∧ q < xBase + ℓ then x.getD (q - xBase) false
      else false := by
    rw [readBit_classicalRun_cnotBlock (.inl (by omega)) h2 X₀ q]
    by_cases hq₂ : xBase ≤ q ∧ q < xBase + ℓ
    · rw [ite_eq_left hq₂, hX₀_zero q (.inr (by omega)), Bool.false_xor,
        hX₀_low (q - xBase) (by omega), ite_eq_right (by omega), ite_eq_left hq₂]
    · rw [ite_eq_right hq₂, ite_eq_right hq₂]
      by_cases hq₁ : 1 ≤ q ∧ q < 1 + ℓ
      · rw [ite_eq_left hq₁, show q = 1 + (q - 1) by omega, hX₀_low _ (by omega)]
        simp
      · rw [ite_eq_right hq₁, hX₀_zero q (by omega)]
  rw [moveInputCodes, classicalRun_append,
    readBit_classicalRun_cnotBlock (.inr (by omega)) (by omega) X₁ p]
  by_cases hp₁ : 1 ≤ p ∧ p < 1 + ℓ
  · rw [ite_eq_left hp₁, hX₁ p, ite_eq_left hp₁, hX₁ (xBase + (p - 1)), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left, Bool.xor_self, ite_eq_right (by omega)]
  · rw [ite_eq_right hp₁, hX₁ p, ite_eq_right hp₁]

/-- Copy `Q` output wires from a shifted compiled circuit at `xBase` into prefix wires
`0 .. Q - 1`. -/
@[expose] def copyQueryCodes (xBase z Q : ℕ) (outputs : List ℕ) : List GateCode :=
  (List.range Q).map fun j => (false, j, [xBase + Reversible.outQubit z (outputs.getD j 0)])

theorem isClassical_copyQueryCodes {W xBase z Q : ℕ} (outputs : List ℕ)
    (hQ : Q ≤ xBase) (hz : xBase + z < W) : IsClassical W (copyQueryCodes xBase z Q outputs) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have := List.mem_range.mp hj
  set out := outputs.getD j 0
  have hout : Reversible.outQubit z out ≤ z := by
    unfold Reversible.outQubit; omega
  exact ⟨rfl, by simp, by simp; omega, fun x hx => by simp at hx; omega⟩

/-- **Copying compiled output wires XORs them into `0 .. Q - 1` and leaves higher wires intact.** -/
theorem readBit_classicalRun_copyQueryCodes {W xBase z Q : ℕ} (outputs : List ℕ)
    (hQ : Q ≤ xBase) (hz : xBase + z < W) (Y : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (copyQueryCodes xBase z Q outputs) Y) p =
      if p < Q then
        readBit Y p ^^ readBit Y (xBase + Reversible.outQubit z (outputs.getD p 0))
      else readBit Y p := by
  set cs := copyQueryCodes xBase z Q outputs
  have hlt (g : GateCode) (hg : g ∈ cs) : target g < W := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    dsimp only [target_mk]
    omega
  have hnd : (cs.map target).Nodup := by
    dsimp only [cs, copyQueryCodes]
    rw [List.map_map]
    simpa only [Function.comp_def, target_mk, List.map_id'] using List.nodup_range
  have hrd (g : GateCode) (hg : g ∈ cs) (g' : GateCode) (hg' : g' ∈ cs) :
      target g ∉ controls g' := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hj
    simp only [target_mk, controls_mk, List.mem_singleton]
    omega
  by_cases hp : p < Q
  · have hg : ((false, p, [xBase + Reversible.outQubit z (outputs.getD p 0)]) : GateCode) ∈ cs :=
      List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩
    have hr := readBit_classicalRun_of_mem hlt hnd hrd Y hg
    simpa only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hp, ↓reduceIte]
      using hr
  · have hne : ∀ g ∈ cs, target g ≠ p := by
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj
      dsimp only [target_mk]
      omega
    rw [readBit_classicalRun_of_forall_ne hne, ite_eq_right hp]

/-- **Coherent `.query` action on a computational basis ket whose response wire `Q` is `false`.** -/
theorem eval_query_ket_of_response_false {Q W : ℕ} (A : Set (List Bool))
    (hqW : Q + 1 ≤ W) {Y : Fin W → Bool} (hresp : readBit Y Q = false) :
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable A Q 1) [.query]) (ket Y) =
      ket (Function.update Y ⟨Q, by omega⟩
        (languageOracleBit A fun i : Fin Q => readBit Y i.val)) := by
  simp only [OracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
    OracleGateCode.toPlacedGate?, hqW, ↓reduceDIte, Circuit.eval_cons, Circuit.eval_nil]
  set emb := Fin.castLEEmb hqW
  obtain ⟨⟨q, y, w⟩, hY⟩ := (queryRegisters emb).symm.surjective Y
  have hq_eq : q = fun i : Fin Q => readBit Y i.val := by
    funext i
    rw [readBit_of_lt Y (by omega), ← hY]
    exact (queryRegisters_symm_query emb q y w i).symm
  have hy0 : y 0 = false := by
    have h := hresp
    rw [readBit_of_lt Y (by omega), ← hY] at h
    exact (queryRegisters_symm_response emb q y w 0).symm.trans h
  rw [← hY, xorQuery_eval_ket]
  congr 1
  funext k
  by_cases hk : (k : ℕ) < Q
  · have hk_eq : k = emb (Fin.castAdd 1 ⟨k.val, hk⟩) := Fin.ext rfl
    rw [hk_eq, queryRegisters_symm_query,
      Function.update_of_ne (Fin.ne_of_val_ne (by simp [emb]; omega)),
      queryRegisters_symm_query]
  · by_cases hkQ : (k : ℕ) = Q
    · have hk_eq : k = emb (Fin.natAdd Q 0) := Fin.ext (by simp [emb, hkQ])
      have hemb0 : emb (Fin.natAdd Q 0) = ⟨Q, by omega⟩ := Fin.ext (by simp [emb])
      rw [hk_eq, queryRegisters_symm_response]
      conv_rhs => rw [hemb0, Function.update_self]
      simp only [Pi.add_apply, Bool.add_eq_xor]
      rw [hy0, Bool.false_xor, languageOracleTable,
        show decide ((0 : Fin 1).val = 0) = true from rfl, Bool.true_and, hY, hq_eq]
    · have hnot : ¬∃ i, emb i = k := by
        rintro ⟨i, rfl⟩
        have hi := i.isLt
        simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at hk hkQ
        omega
      rw [queryRegisters_symm_workspace emb q _ w k hnot,
        Function.update_of_ne (Fin.ne_of_val_ne hkQ),
        queryRegisters_symm_workspace emb q y w k hnot]

/-- **Shifted reversible evaluation of a typed Boolean circuit**: when `Y₀` vanishes below `xB`
and holds `w` (padded with zeros) on `xB .. xB + z`, running `Reversible.codes` shifted by `xB`
preserves all wires below `xB` and places each Boolean output `j` on
`xB + Reversible.outQubit z (C.code.2.getD j 0)`. -/
theorem readBit_shiftedCodes_outQubit {W xB inW outW : ℕ}
    (C : Circuits.Circuit Circuits.Boolean.signature inW outW)
    (hz_le : xB + (inW + C.code.1.length + 1) ≤ W)
    {w : List Bool} (hw : w.length = inW)
    {Y₀ : Fin W → Bool}
    (hlow : ∀ p < xB, readBit Y₀ p = false)
    (hblk : ∀ p, xB ≤ p → p < xB + (inW + C.code.1.length + 1) →
      readBit Y₀ p = w.getD (p - xB) false) :
    let z := inW + C.code.1.length
    let Y₁ := classicalRun ((Reversible.codes inW z C.code.1).map (GateCode.shift xB)) Y₀
    (∀ p < xB, readBit Y₁ p = false) ∧
      ∀ j : Fin outW,
        readBit Y₁ (xB + Reversible.outQubit z (C.code.2.getD j.val 0)) =
          C.eval Circuits.Boolean.interpretation (fun i => w[i.val]'(by omega)) j := by
  dsimp only
  set z := inW + C.code.1.length
  have heval_sub : IsClassical (z + 1) (Reversible.codes inW z C.code.1) :=
    Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z)
  set Y₁ := classicalRun ((Reversible.codes inW z C.code.1).map (GateCode.shift xB)) Y₀
  have hY₁_eq : Y₁ = glue (blockEmb xB hz_le)
      (classicalRun (Reversible.codes inW z C.code.1) (Y₀ ∘ blockEmb xB hz_le)) Y₀ :=
    classicalRun_map_shift hz_le heval_sub Y₀
  have hY₀_blk (p : ℕ) : readBit (Y₀ ∘ blockEmb xB hz_le) p = w.getD p false := by
    by_cases hp : p < z + 1
    · rw [readBit_of_lt _ hp, Function.comp_apply,
        ← readBit_fin Y₀ (blockEmb xB hz_le ⟨p, hp⟩), blockEmb_apply_val]
      rw [hblk (p + xB) (by omega) (by dsimp [z] at hp; omega), Nat.add_sub_cancel_right]
    · rw [readBit_of_le _ (not_lt.mp hp), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by dsimp [z] at hp; omega), Option.getD_none]
  refine ⟨fun p hp => ?_, fun j => ?_⟩
  · rw [hY₁_eq, readBit_of_lt _ (by omega), glue_blockEmb_apply hz_le]
    dsimp only
    rw [dite_eq_right (by omega), ← readBit_of_lt Y₀ (by omega), hlow p hp]
  · have hout_le : Reversible.outQubit z (C.code.2.getD j.val 0) ≤ z := by
      unfold Reversible.outQubit; omega
    have hp' : Reversible.outQubit z (C.code.2.getD j.val 0) < z + 1 := by omega
    have hidxW : xB + Reversible.outQubit z (C.code.2.getD j.val 0) < W := by
      dsimp [z] at hout_le; omega
    rw [hY₁_eq, readBit_of_lt _ hidxW, glue_blockEmb_apply hz_le]
    dsimp only
    rw [dite_eq_left ⟨by omega, by dsimp [z] at hp'; omega⟩]
    have hfin : (⟨xB + Reversible.outQubit z (C.code.2.getD j.val 0) - xB,
        by dsimp [z] at hp'; omega⟩ : Fin (z + 1)) =
        ⟨Reversible.outQubit z (C.code.2.getD j.val 0), hp'⟩ :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hfin,
      ← readBit_fin (classicalRun (Reversible.codes inW z C.code.1) (Y₀ ∘ blockEmb xB hz_le)),
      Reversible.readBit_classicalRun_codes le_rfl (Nat.lt_succ_self z) hw hY₀_blk]
    dsimp only
    have hwFin : (List.ofFn fun i : Fin inW => w[i.val]'(by omega)) = w := by
      apply List.ext_getElem (by simp [hw])
      intro i _ _; simp
    rw [Circuits.Circuit.eval_eq_evalOutput, hwFin]
    have hj_c2 : C.code.2.getD j.val 0 = (C.outputs j).toNat := by
      simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD, j.isLt]
    have hout_z : (C.outputs j).toNat ≤ z := by
      dsimp [z]; rw [Circuits.Circuit.length_code_fst]
      exact (C.outputs j).toNat_lt.le
    rw [hj_c2, Reversible.outQubit, min_eq_right hout_z, Circuits.Boolean.evalOutput]

/-- Reversible classical gate codes evaluating a 1-output compiled Boolean circuit at offset `xB`
and XORing its output bit `0` onto qubit `0`. -/
@[expose] def compileBoolBitCodes (inW xB : ℕ)
    (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) : List GateCode :=
  let z := inW + code.1.length
  ((Reversible.codes inW z code.1).map (GateCode.shift xB)) ++
    [(false, 0, [xB + Reversible.outQubit z (code.2.getD 0 0)])]

theorem isClassical_compileBoolBitCodes {W inW xB : ℕ}
    (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ)
    (hxB : 0 < xB) (hzW : xB + (inW + code.1.length + 1) ≤ W) :
    IsClassical W (compileBoolBitCodes inW xB code) := by
  dsimp only [compileBoolBitCodes]
  set z := inW + code.1.length
  refine IsClassical.append.mpr ⟨isClassical_map_shift hzW
    (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z)), fun g hg => ?_⟩
  rw [List.mem_singleton.mp hg]
  exact ⟨rfl, by simp [GateCode.WellFormed, Reversible.outQubit]; omega⟩

/-- **Acceptance characterization of `compileBoolBitCodes`**: when `Y₀` vanishes below `xB > 0`
and holds `w` (padded with zeros) on `xB .. xB + inW + C.code.1.length`, running
`compileBoolBitCodes inW xB C.code` sets qubit `0` to `C`'s output bit `0`. -/
theorem mem_accepting_classicalRun_compileBoolBitCodes {W xB inW : ℕ}
    (C : Circuits.Circuit Circuits.Boolean.signature inW 1)
    (hxB : 0 < xB) (hz_le : xB + (inW + C.code.1.length + 1) ≤ W)
    {w : List Bool} (hw : w.length = inW)
    {Y₀ : Fin W → Bool}
    (hlow : ∀ p < xB, readBit Y₀ p = false)
    (hblk : ∀ p, xB ≤ p → p < xB + (inW + C.code.1.length + 1) →
      readBit Y₀ p = w.getD (p - xB) false) :
    classicalRun (compileBoolBitCodes inW xB C.code) Y₀ ∈ accepting W ↔
      C.eval Circuits.Boolean.interpretation (fun i => w[i.val]'(by omega)) 0 = true := by
  have hW_pos : 0 < W := by omega
  obtain ⟨hY₁_low, hY₁_out⟩ := readBit_shiftedCodes_outQubit C hz_le hw hlow hblk
  rw [compileBoolBitCodes, mem_accepting hW_pos,
    ← readBit_of_lt (classicalRun _ Y₀) hW_pos, classicalRun_append]
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk, controls_mk,
    hW_pos, and_self, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
  rw [hY₁_low 0 hxB, Bool.false_xor]
  exact iff_of_eq (congrArg (· = true) (hY₁_out 0))

/-- **Uncomputing copied query wires and shifted scratch wires after updating wire `Q`.** -/
theorem classicalRun_uncompute_copy_and_eval {W xB z Q : ℕ} (outputs : List ℕ)
    {subG : List GateCode} (hsub : IsClassical (z + 1) subG)
    (hz_le : xB + (z + 1) ≤ W) (hQxB : Q < xB) (hQW : Q < W)
    (Y₀ : Fin W → Bool) (bit : Bool) :
    let evalG := subG.map (GateCode.shift xB)
    let copyG := copyQueryCodes xB z Q outputs
    classicalRun (copyG ++ evalG.reverse)
      (Function.update (classicalRun (evalG ++ copyG) Y₀) ⟨Q, hQW⟩ bit) =
      Function.update Y₀ ⟨Q, hQW⟩ bit := by
  dsimp only
  set evalG := subG.map (GateCode.shift xB)
  set copyG := copyQueryCodes xB z Q outputs
  have heval_cls : IsClassical W evalG := isClassical_map_shift hz_le hsub
  set Y₁ := classicalRun evalG Y₀
  set Y₂ := classicalRun copyG Y₁
  rw [classicalRun_append evalG copyG Y₀, classicalRun_append copyG evalG.reverse]
  have hcopy_ht : ∀ g ∈ copyG, target g ≠ Q := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    dsimp only [target_mk]
    omega
  have hcopy_hc : ∀ g ∈ copyG, Q ∉ controls g := by
    intro g hg
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
    simp only [controls_mk, List.mem_singleton]
    omega
  have hcopy_idem : classicalRun copyG Y₂ = Y₁ := by
    refine funext_readBit fun p => ?_
    rw [readBit_classicalRun_copyQueryCodes outputs hQxB.le (by omega) Y₂ p]
    split_ifs with hp_lt
    · rw [readBit_classicalRun_copyQueryCodes outputs hQxB.le (by omega) Y₁ p, ite_eq_left hp_lt,
        readBit_classicalRun_copyQueryCodes outputs hQxB.le (by omega) Y₁
          (xB + Reversible.outQubit z (outputs.getD p 0)),
        ite_eq_right (by omega), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [readBit_classicalRun_copyQueryCodes outputs hQxB.le (by omega) Y₁ p, ite_eq_right hp_lt]
  have heval_ht : ∀ g ∈ evalG.reverse, target g ≠ Q := by
    intro g hg
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    dsimp only [target, GateCode.shift, GateCode.relabel]
    omega
  have heval_hc : ∀ g ∈ evalG.reverse, Q ∉ controls g := by
    intro g hg hmem
    obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    obtain ⟨c, _, hceq⟩ := List.mem_map.mp hmem
    omega
  rw [classicalRun_update_of_disjoint hQW hcopy_ht hcopy_hc Y₂ bit, hcopy_idem,
    classicalRun_update_of_disjoint hQW heval_ht heval_hc Y₁ bit,
    ← classicalUnrun_eq_classicalRun_reverse, classicalUnrun_classicalRun heval_cls Y₀]

/-- A classical–query–classical instruction block `pre ++ [.query] ++ post` is well-formed
whenever `pre` and `post` are classical on `W` and the query/response registers fit in `W`. -/
theorem wellFormed_classical_query_classical {W qW rW : ℕ} {pre post : List GateCode}
    (hpre : IsClassical W pre) (hpost : IsClassical W post) (hqr : qW + rW ≤ W) :
    ∀ inst ∈ (pre.map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
        (post.map fun g => OracleGateCode.gate (false, g)),
      inst.WellFormed qW rW W := by
  intro inst hinst
  rcases List.mem_append.mp hinst with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      exact (hpre g hg).2
    · rw [List.mem_singleton.mp h]
      exact hqr
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    exact (hpost g hg).2

/-! ### Polynomial-time gate-list combinators -/

section PolyTime

open _root_.Turing.MultiTapeTM

private theorem computableInPolyTime_outQubit {γ : Type} {enc : γ ↪ List Bool} {z i : γ → ℕ}
    (hz : ComputableInPolyTime z enc encUnary) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun c => Reversible.outQubit (z c) (i c)) enc encUnary := by
  unfold Reversible.outQubit
  fun_prop

theorem computableInPolyTime_notGate {γ : Type} {enc : γ ↪ List Bool} {tgt : γ → ℕ}
    (htgt : ComputableInPolyTime tgt enc encUnary) :
    ComputableInPolyTime (fun c => ((false, tgt c, []) : GateCode)) enc encGateCode :=
  (ComputableInPolyTime.const false).prod (htgt.prod (.const []))

theorem computableInPolyTime_cnotGate {γ : Type} {enc : γ ↪ List Bool} {tgt ctrl : γ → ℕ}
    (htgt : ComputableInPolyTime tgt enc encUnary)
    (hctrl : ComputableInPolyTime ctrl enc encUnary) :
    ComputableInPolyTime (fun c => ((false, tgt c, [ctrl c]) : GateCode)) enc encGateCode :=
  (ComputableInPolyTime.const false).prod (htgt.prod (hctrl.cons' (.const [])))

theorem computableInPolyTime_swapStoreCodes {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun c => ([(false, a c, [b c]), (false, b c, [a c])] : List GateCode))
      enc (encList encGateCode) :=
  (computableInPolyTime_cnotGate ha hb).cons'
    ((computableInPolyTime_cnotGate hb ha).cons' (.const []))

@[fun_prop] theorem computableInPolyTime_moveInputCodes {γ : Type} {enc : γ ↪ List Bool}
    {xB ℓ : γ → ℕ} (hxB : ComputableInPolyTime xB enc encUnary)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun c => moveInputCodes (xB c) (ℓ c)) enc (encList encGateCode) := by
  unfold moveInputCodes
  fun_prop

theorem computableInPolyTime_map_shift {γ : Type} {enc : γ ↪ List Bool}
    {o : γ → ℕ} {gs : γ → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map (GateCode.shift (o c)))
      enc (encList encGateCode) := by
  have hshift (o : ℕ) : GateCode.shift o = fun g => (g.1, g.2.1 + o, g.2.2.map (· + o)) := rfl
  simp only [hshift]
  fun_prop

theorem computableInPolyTime_copyQueryCodes {γ : Type} {enc : γ ↪ List Bool}
    {xB z Q : γ → ℕ} {outputs : γ → List ℕ}
    (hxB : ComputableInPolyTime xB enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary)
    (hout : ComputableInPolyTime outputs enc (encList encNat)) :
    ComputableInPolyTime (fun c => copyQueryCodes (xB c) (z c) (Q c) (outputs c))
      enc (encList encGateCode) :=
  let hp1 := ComputableInPolyTime.fst enc encUnary
  let hp2 := ComputableInPolyTime.snd enc encUnary
  let hget := ComputableInPolyTime.listGetDWithInput (hout.comp hp1) hp2 0
  let hctrl := ComputableInPolyTime.unary_add' (hxB.comp hp1)
    (computableInPolyTime_outQubit (hz.comp hp1) hget)
  ComputableInPolyTime.mapWithInput (f := fun c j =>
      (false, j, [xB c + Reversible.outQubit (z c) ((outputs c).getD j 0)]))
    (ComputableInPolyTime.range.comp hQ)
    (computableInPolyTime_cnotGate hp2 hctrl)

theorem computableInPolyTime_copyOutCode {γ : Type} {enc : γ ↪ List Bool}
    {xB z : γ → ℕ} {outputs : γ → List ℕ}
    (hxB : ComputableInPolyTime xB enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary)
    (hout : ComputableInPolyTime outputs enc (encList encNat)) :
    ComputableInPolyTime
      (fun c => ([(false, 0, [xB c + Reversible.outQubit (z c) ((outputs c).getD 0 0)])] :
        List GateCode))
      enc (encList encGateCode) :=
  let hget := ComputableInPolyTime.listGetDWithInput hout (.const 0) 0
  let hctrl := ComputableInPolyTime.unary_add' hxB (computableInPolyTime_outQubit hz hget)
  (computableInPolyTime_cnotGate (.const 0) hctrl).cons' (.const [])

theorem computableInPolyTime_compileBoolBitCodes {γ : Type} {enc : γ ↪ List Bool}
    {inW xB : γ → ℕ} {code : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hinW : ComputableInPolyTime inW enc encUnary)
    (hxB : ComputableInPolyTime xB enc encUnary)
    (hcode : ComputableInPolyTime code enc Circuits.Boolean.encCode) :
    ComputableInPolyTime (fun c => compileBoolBitCodes (inW c) (xB c) (code c))
      enc (encList encGateCode) :=
  let hz := ComputableInPolyTime.unary_add' hinW
    ((ComputableInPolyTime.length_list Circuits.Boolean.encGate).comp hcode.fst')
  let hcodes := Reversible.computableInPolyTime_codes hinW hz hcode.fst'
  ComputableInPolyTime.listAppend'
    (computableInPolyTime_map_shift hxB hcodes)
    (computableInPolyTime_copyOutCode hxB hz hcode.snd')

theorem computableInPolyTime_toOracleGates {γ : Type} {enc : γ ↪ List Bool}
    {gs : γ → List GateCode} (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map fun g => OracleGateCode.gate (false, g))
      enc (encList encOracleGateCode) :=
  let hphase : ComputableInPolyTime (fun p : γ × GateCode => ((false, p.2) : PhaseGateCode))
      (encProd enc encGateCode) encPhaseGateCode :=
    ((ComputableInPolyTime.const false).prod (.snd enc encGateCode)).of_enc_eq fun _ => rfl
  ComputableInPolyTime.mapWithInput (f := fun _ g => OracleGateCode.gate (false, g))
    hgs (OracleGateCode.computableInPolyTime_gate hphase)

theorem computableInPolyTime_oracleCircuitDescription {γ : Type} {enc : γ ↪ List Bool}
    {w qW rW qiW oW : γ → ℕ} {insts : γ → OracleCircuit}
    (hw : ComputableInPolyTime w enc encUnary)
    (hqW : ComputableInPolyTime qW enc encUnary)
    (hrW : ComputableInPolyTime rW enc encUnary)
    (hqiW : ComputableInPolyTime qiW enc encUnary)
    (hoW : ComputableInPolyTime oW enc encUnary)
    (hinsts : ComputableInPolyTime insts enc (encList encOracleGateCode)) :
    ComputableInPolyTime
      (fun c => ({ width := w c, queryWidth := qW c, responseWidth := rW c,
                   quantumInputWidth := qiW c, outputWidth := oW c,
                   instructions := insts c } : OracleCircuitDescription))
      enc encOracleCircuitDescription := by
  open scoped OracleCircuitDescription in
  fun_prop

end PolyTime

end Cslib.Quantum
