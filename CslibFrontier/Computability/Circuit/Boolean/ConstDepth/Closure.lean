/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Advice
public import CslibFrontier.Computability.Circuit.Boolean.Substitution
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton

/-!
# Advice hardwiring and nonuniform quantifier elimination for `TC0Wires` and `NCⁱ`

This module defines encoded-problem counterparts (`ConstDepthWiresOn`, `TC0WiresOn`, `NCOn`) of
wire-bounded constant-depth and polylogarithmic-depth nonuniform Boolean circuit classes, proves
closure under source rewiring and polynomial-length advice/prefix hardwiring, and derives
nonuniform quantifier elimination for the polynomial hierarchy.

Hardwiring constants and rewiring inputs (`Circuit.exists_comp_sources`,
`Unbounded.exists_comp_sources`) adds at most `1` to depth, `2` constant gates, and `0` wires
(`totalFanIn`) over any basis containing `Unbounded.signature`; over the De Morgan basis,
`substituteCircuit` (`CslibFrontier.Computability.Circuit.Boolean.Substitution`) provides the
analogous `+1` depth, `+2` gate hardwiring directly (`NC.of_prefix`, `NC.of_advice`).

Combining advice hardwiring with `P/poly = P/advice` (`PPoly_subset_PAdvice`) shows that any
nonuniform circuit class closed under polynomial-length advice contains `P/poly` as soon as it
contains `P` (`Complexity.PPoly_subset_of_P_subset_of_advice`). Together with Karp–Lipton
nonuniform quantifier elimination (`Complexity.PH_subset_PPolyOn_of_NP_subset_PPoly`) and the
inclusions `TC0Wires ⊆ NC 1 ⊆ PPoly` and `NC i ⊆ PPoly`, this yields:

* `NP ⊆ TC0Wires ⟹ PH enc ⊆ TC0WiresOn enc` (for every instance encoding `enc`),
* `NP ⊆ NC i ⟹ PH enc ⊆ NCOn i enc` (for every `i` and every instance encoding `enc`).

## Main definitions

* `Cslib.Circuits.Boolean.ConstDepthWiresOn`, `Cslib.Circuits.Boolean.TC0WiresOn`,
  `Cslib.Circuits.Boolean.NCOn`: encoded-instance counterparts of `ConstDepthWires`, `TC0Wires`,
  and `NC i`.

## Main results

* `Cslib.Circuits.Boolean.TC0WiresOn_eq_constDepthWiresOn_threshold`: `TC0WiresOn` equals
  wire-bounded threshold circuits on every encoding.
* `Cslib.Circuits.Boolean.Circuit.exists_comp_sources`,
  `Cslib.Circuits.Boolean.Unbounded.exists_comp_sources`: hardwiring constants and rewiring inputs
  at `+1` depth, `+2` gates, and `+0` wires.
* `Cslib.Circuits.Boolean.ConstDepthWires.of_advice`, `Cslib.Circuits.Boolean.NC.of_prefix`,
  `Cslib.Circuits.Boolean.NC.of_advice`: closure under polynomially long advice/prefix strings.
* `Cslib.Complexity.PPoly_subset_of_P_subset_of_advice`: `P ⊆ 𝒞` implies `P/poly ⊆ 𝒞` for any
  circuit class `𝒞` closed under polynomial-length advice.
* `Cslib.Complexity.exists_mem_of_mem_PH_of_NP_subset_of_advice`,
  `Cslib.Complexity.PH_subset_TC0WiresOn_of_NP_subset_TC0Wires`,
  `Cslib.Complexity.PH_subset_NCOn_of_NP_subset_NC`: nonuniform quantifier elimination for
  `TC0Wires` and `NC i`.

## References

* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.3–6.4][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

/-! ### Encoded-problem circuit classes -/

/-- Problems whose encoded instances agree with a language in `ConstDepthWires I`. -/
@[expose] def ConstDepthWiresOn {α : Type*} {σ : Signature} (I : Interpretation σ Bool)
    (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ L ∈ ConstDepthWires I, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Problems whose encoded instances agree with a language in `TC0Wires`. -/
@[expose] def TC0WiresOn {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  ConstDepthWiresOn (Unbounded.extInterpretation majority) enc

/-- Problems whose encoded instances agree with a language in `NC i`. -/
@[expose] def NCOn {α : Type*} (i : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ L ∈ NC i, ∀ a, a ∈ A ↔ enc a ∈ L}

/-- Over bitstrings (`encBits`), membership in `ConstDepthWiresOn I encBits` is membership in
`ConstDepthWires I`. -/
@[simp] theorem mem_ConstDepthWiresOn_encBits_iff {σ : Signature} {I : Interpretation σ Bool}
    {A : Language Bool} :
    (A : Set (List Bool)) ∈ ConstDepthWiresOn I encBits ↔ A ∈ ConstDepthWires I :=
  ⟨fun ⟨L, hL, h⟩ => (Language.ext fun w => h w : A = L) ▸ hL,
    fun hA => ⟨A, hA, fun _ => Iff.rfl⟩⟩

/-- Over bitstrings (`encBits`), membership in `TC0WiresOn encBits` is membership in `TC0Wires`. -/
@[simp] theorem mem_TC0WiresOn_encBits_iff {A : Language Bool} :
    (A : Set (List Bool)) ∈ TC0WiresOn encBits ↔ A ∈ TC0Wires :=
  mem_ConstDepthWiresOn_encBits_iff

/-- Over bitstrings (`encBits`), membership in `NCOn i encBits` is membership in `NC i`. -/
@[simp] theorem mem_NCOn_encBits_iff {i : ℕ} {A : Language Bool} :
    (A : Set (List Bool)) ∈ NCOn i encBits ↔ A ∈ NC i :=
  ⟨fun ⟨L, hL, h⟩ => (Language.ext fun w => h w : A = L) ▸ hL,
    fun hA => ⟨A, hA, fun _ => Iff.rfl⟩⟩

/-- `TC0WiresOn enc` equals wire-bounded threshold circuits on `enc`. -/
theorem TC0WiresOn_eq_constDepthWiresOn_threshold {α : Type*} (enc : α ↪ List Bool) :
    TC0WiresOn enc = ConstDepthWiresOn Threshold.interpretation enc := by
  ext A
  change (∃ L ∈ TC0Wires, _) ↔ ∃ L ∈ ConstDepthWires Threshold.interpretation, _
  rw [TC0Wires_eq_constDepthWires_threshold]

/-! ### Source rewiring and constant hardwiring -/

/-- Index into `(Circuit.id σ n).append (cFalse.append cTrue)` carrying a variable or Boolean
constant. -/
private def sourceIdx {n : ℕ} : Fin n ⊕ Bool → Fin (n + (1 + 1))
  | .inl i => Fin.castAdd (1 + 1) i
  | .inr false => Fin.natAdd n (Fin.castAdd 1 (0 : Fin 1))
  | .inr true => Fin.natAdd n (Fin.natAdd 1 (0 : Fin 1))

/-- **Source substitution in any basis with constant circuits.** Composing `C` with a source
substitution `ρ : Fin N → Fin n ⊕ Bool` using constant circuits `cFalse` and `cTrue` computes
`x ↦ C.eval I (substitute ρ x)` with depth at most `C.depth + max cFalse.depth cTrue.depth`,
`C.size + cFalse.size + cTrue.size` gates, and `C.totalFanIn + cFalse.totalFanIn + cTrue.totalFanIn`
wires. -/
theorem Circuit.exists_comp_sources {σ : Signature} {I : Interpretation σ Bool} {n N m : ℕ}
    (cFalse cTrue : Circuit σ n 1)
    (hFalse : ∀ x, cFalse.eval I x 0 = false)
    (hTrue : ∀ x, cTrue.eval I x 0 = true)
    (C : Circuit σ N m) (ρ : Fin N → Fin n ⊕ Bool) :
    ∃ D : Circuit σ n m,
      (∀ x, D.eval I x = C.eval I (substitute ρ x)) ∧
      D.depth ≤ C.depth + max cFalse.depth cTrue.depth ∧
      D.size = C.size + cFalse.size + cTrue.size ∧
      D.totalFanIn = C.totalFanIn + cFalse.totalFanIn + cTrue.totalFanIn := by
  let srcLayer : Circuit σ n N :=
    (Circuit.wiring σ (fun j => sourceIdx (ρ j))).comp
      ((Circuit.id σ n).append (cFalse.append cTrue))
  have hsrc_eval (x : BitString n) : srcLayer.eval I x = substitute ρ x := by
    funext j
    simp only [srcLayer, Circuit.eval_comp, Circuit.eval_wiring, substitute]
    rcases h : ρ j with i | (_ | _)
    · simp [sourceIdx, Circuit.eval_append, Circuit.id, h]
    · simp only [Function.comp_apply, h, sourceIdx, Circuit.eval_append, Fin.append_right,
        Fin.append_left, Sum.elim_inr, id_eq]
      exact hFalse x
    · simp only [Function.comp_apply, h, sourceIdx, Circuit.eval_append, Fin.append_right,
        Sum.elim_inr, id_eq]
      exact hTrue x
  have hsrc_depth : srcLayer.depth ≤ max cFalse.depth cTrue.depth := by
    refine (Circuit.depth_comp_le _ _).trans ?_
    rw [Circuit.depth_wiring, Nat.zero_add]
    refine (Circuit.depth_append_le _ _).trans ?_
    have hid : (Circuit.id σ n).depth = 0 := Circuit.depth_wiring _
    rw [hid]
    exact max_le (Nat.zero_le _) (Circuit.depth_append_le cFalse cTrue)
  have hsrc_size : srcLayer.size = cFalse.size + cTrue.size := by
    simp [srcLayer, Circuit.size_comp, Circuit.size_append, Circuit.id]
  have hsrc_wire : srcLayer.totalFanIn = cFalse.totalFanIn + cTrue.totalFanIn := by
    simp only [srcLayer, Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_wiring,
      Circuit.cost_program_append, Circuit.id, Nat.add_zero, Nat.zero_add]
  refine ⟨C.comp srcLayer, fun x => ?_, ?_, ?_, ?_⟩
  · rw [Circuit.eval_comp, hsrc_eval x]
  · exact (Circuit.depth_comp_le C srcLayer).trans (Nat.add_le_add_left hsrc_depth C.depth)
  · rw [Circuit.size_comp, hsrc_size]
    omega
  · change (C.comp srcLayer).program.cost σ.Arity = _
    rw [Circuit.cost_program_comp]
    change srcLayer.totalFanIn + C.totalFanIn = _
    rw [hsrc_wire]
    omega

/-- **Source substitution over any basis extending `Unbounded.signature`**: `+1` depth, `+2` gates,
and `+0` wires (`totalFanIn`). -/
theorem Unbounded.exists_comp_sources {σ : Signature} (φ : Unbounded.signature.Hom σ)
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I] {n N m : ℕ}
    (C : Circuit σ N m) (ρ : Fin N → Fin n ⊕ Bool) :
    ∃ D : Circuit σ n m,
      (∀ x, D.eval I x = C.eval I (substitute ρ x)) ∧
      D.depth ≤ C.depth + 1 ∧
      D.size = C.size + 2 ∧
      D.totalFanIn = C.totalFanIn := by
  obtain ⟨D, heval, hdepth, hsize, hwire⟩ :=
    Circuit.exists_comp_sources (I := I)
      (Unbounded.constCircuit (n := n) φ false) (Unbounded.constCircuit (n := n) φ true)
      (fun x => Unbounded.eval_constCircuit false x 0)
      (fun x => Unbounded.eval_constCircuit true x 0) C ρ
  refine ⟨D, heval, hdepth.trans ?_, ?_, ?_⟩
  · exact Nat.add_le_add_left (max_le (Unbounded.depth_constCircuit_le false)
      (Unbounded.depth_constCircuit_le true)) C.depth
  · rw [hsize, Unbounded.size_constCircuit, Unbounded.size_constCircuit]
  · have hcc (b : Bool) : (Unbounded.constCircuit (n := n) φ b).totalFanIn = 0 := by
      cases b <;>
        rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
          Circuit.cost_program_oneGate]
    rw [hwire, hcc, hcc]
    omega

/-! ### Advice and prefix hardwiring for `ConstDepthWires` and `NCⁱ` -/

/-- The slice of `L` at length `n` is obtained by prepending the prefix `p n` to the slice of `M`
at length `(p n).length + n`. -/
private theorem slice_eq_substitute_prependInputs {L M : Language Bool} (p : ℕ → List Bool)
    (h : ∀ x, x ∈ L ↔ p x.length ++ x ∈ M) (n : ℕ) :
    L.slice n = fun x => M.slice ((p n).length + n)
      (substitute (prependInputs fun j : Fin (p n).length => (p n)[j]) x) := by
  let a : Fin (p n).length → Bool := fun j => (p n)[j]
  have ha : List.ofFn a = p n := List.ofFn_getElem
  funext x
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
    substitute_prependInputs, List.ofFn_fin_append, ha, h, List.length_ofFn]

/-- **Hardwiring polynomial-length advice in `ConstDepthWires I`** over any basis containing
`Unbounded.signature`: fixing the advice prefix adds at most `1` to depth, `2` gates, and `0` wires.
-/
theorem ConstDepthWires.of_advice {σ : Signature} (φ : Unbounded.signature.Hom σ)
    {I : Interpretation σ Bool} [φ.Preserves Unbounded.interpretation I]
    {L M : Language Bool} (hM : M ∈ ConstDepthWires I) (α : ℕ → List Bool)
    (hα : PolynomiallyBounded fun n => (α n).length)
    (h : ∀ x, x ∈ L ↔ delimit (α x.length) ++ x ∈ M) :
    L ∈ ConstDepthWires I := by
  obtain ⟨d, s, hs, hC⟩ := hM
  refine ⟨d + 1, fun n => s (2 * (α n).length + 1 + n) + 2, by fun_prop, fun n => ?_⟩
  let a : Fin (delimit (α n)).length → Bool := fun j => (delimit (α n))[j]
  obtain ⟨C, hCc, hCd, hCs, hCw⟩ := hC ((delimit (α n)).length + n)
  obtain ⟨D, hDeval, hDd, hDs, hDw⟩ := Unbounded.exists_comp_sources (I := I) φ C (prependInputs a)
  refine ⟨D, fun x => ?_, hDd.trans (Nat.add_le_add_right hCd 1), ?_, ?_⟩
  · rw [hDeval x, hCc (substitute (prependInputs a) x),
      slice_eq_substitute_prependInputs (fun m => delimit (α m)) h n]
    rfl
  · have hCs' : C.size ≤ s (2 * (α n).length + 1 + n) := by simpa only [length_delimit] using hCs
    beta_reduce; omega
  · have hCw' : C.totalFanIn ≤ s (2 * (α n).length + 1 + n) := by
      simpa only [length_delimit] using hCw
    beta_reduce; omega

/-- Logarithmic bound for a polynomially bounded length: if `m ≤ k * (n + 1) ^ k`, then
`Nat.log 2 m + 1 ≤ (2 * k + 1) * (Nat.log 2 n + 1)`. -/
private theorem nat_log_add_one_le_of_le_mul_pow {m n k : ℕ} (h : m ≤ k * (n + 1) ^ k) :
    Nat.log 2 m + 1 ≤ (2 * k + 1) * (Nat.log 2 n + 1) := by
  have hk2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have hn1 : n + 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hm_pow : m ≤ 2 ^ (2 * k * (Nat.log 2 n + 1)) := by
    calc m ≤ k * (n + 1) ^ k := h
      _ ≤ 2 ^ k * (2 ^ (Nat.log 2 n + 1)) ^ k :=
          Nat.mul_le_mul hk2 (Nat.pow_le_pow_left hn1 k)
      _ = 2 ^ (k + k * (Nat.log 2 n + 1)) := by
          rw [← pow_mul, ← pow_add, mul_comm (Nat.log 2 n + 1) k]
      _ ≤ 2 ^ (2 * k * (Nat.log 2 n + 1)) := by
          apply Nat.pow_le_pow_right (by decide)
          have : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
          nlinarith
  have hlog : Nat.log 2 m ≤ 2 * k * (Nat.log 2 n + 1) := by
    simpa only [Nat.log_pow one_lt_two] using Nat.log_mono_right (b := 2) hm_pow
  have : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
  nlinarith

/-- **Hardwiring a polynomial-length prefix in `NC i`** for every `i : ℕ`, using
`substituteCircuit`: since the prefixed input length is polynomial in `n`, its logarithm increases
by at most a constant factor, and `substituteCircuit` adds at most `1` to depth and `2` gates. -/
theorem NC.of_prefix {i : ℕ} {L M : Language Bool} (hM : M ∈ NC i) (p : ℕ → List Bool)
    (hp : PolynomiallyBounded fun n => (p n).length)
    (h : ∀ x, x ∈ L ↔ p x.length ++ x ∈ M) :
    L ∈ NC i := by
  obtain ⟨c, s, hs, hC⟩ := hM
  have hlen_poly : PolynomiallyBounded fun n => (p n).length + n := by fun_prop
  obtain ⟨c₀, d₀, hcd⟩ := polynomiallyBounded_iff_le.1 hlen_poly
  let k := max c₀ d₀
  have hlen_le (n : ℕ) : (p n).length + n ≤ k * (n + 1) ^ k :=
    (hcd n).trans (Nat.mul_le_mul (le_max_left c₀ d₀)
      (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right c₀ d₀)))
  refine ⟨c * (2 * k + 1) ^ i + 1, fun n => s ((p n).length + n) + 2, by fun_prop, fun n => ?_⟩
  let a : Fin (p n).length → Bool := fun j => (p n)[j]
  obtain ⟨C, hCc, hCd, hCs⟩ := hC ((p n).length + n)
  let D : Circuit signature n 1 := C.comp (substituteCircuit (prependInputs a))
  refine ⟨D, fun x => ?_, ?_, ?_⟩
  · rw [show D.eval interpretation x = C.eval interpretation (substitute (prependInputs a) x) by
      rw [Circuit.eval_comp, eval_substituteCircuit], hCc (substitute (prependInputs a) x),
      slice_eq_substitute_prependInputs p h n]
    rfl
  · have hlog := nat_log_add_one_le_of_le_mul_pow (hlen_le n)
    have hpow : (Nat.log 2 ((p n).length + n) + 1) ^ i ≤
        (2 * k + 1) ^ i * (Nat.log 2 n + 1) ^ i := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hlog i
    have h1 : 1 ≤ (Nat.log 2 n + 1) ^ i := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hDd : D.depth ≤ C.depth + 1 :=
      (Circuit.depth_comp_le _ _).trans (Nat.add_le_add_left (depth_substituteCircuit_le _) _)
    calc D.depth ≤ C.depth + 1 := hDd
      _ ≤ c * (Nat.log 2 ((p n).length + n) + 1) ^ i + 1 := Nat.add_le_add_right hCd 1
      _ ≤ c * ((2 * k + 1) ^ i * (Nat.log 2 n + 1) ^ i) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) 1
      _ ≤ (c * (2 * k + 1) ^ i + 1) * (Nat.log 2 n + 1) ^ i := by
          rw [Nat.add_mul, one_mul, mul_assoc]
          exact Nat.add_le_add_left h1 _
  · simp only [D, Circuit.size_comp, size_substituteCircuit]
    omega

/-- **Hardwiring polynomial-length advice in `NC i`** for every `i : ℕ`, specializing `NC.of_prefix`
to framed advice strings. -/
theorem NC.of_advice {i : ℕ} {L M : Language Bool} (hM : M ∈ NC i) (α : ℕ → List Bool)
    (hα : PolynomiallyBounded fun n => (α n).length)
    (h : ∀ x, x ∈ L ↔ delimit (α x.length) ++ x ∈ M) :
    L ∈ NC i :=
  NC.of_prefix hM (fun n => delimit (α n)) (by
    have hlen : (fun n => (delimit (α n)).length) = fun n => 2 * (α n).length + 1 :=
      funext fun n => length_delimit (α n)
    rw [hlen]
    fun_prop) h

end Cslib.Circuits.Boolean

namespace Cslib.Complexity

open Circuits Circuits.Boolean Turing.MultiTapeTM

/-! ### `P ⊆ 𝒞 ⟹ P/poly ⊆ 𝒞` and nonuniform `PH` quantifier elimination -/

/-- **Nonuniform collapse of `P/poly` into any advice-closed class containing `P`.**
If `𝒞 : Set (Language Bool)` contains `P encBits` and is closed under hardwiring polynomially long
advice strings, then `PPoly ⊆ 𝒞`: by `PPoly = P/advice` (`PPoly_subset_PAdvice`), every language in
`P/poly` is decided by a polynomial-time machine on `(α |x|, x)`, whose `undelimit`/`dropDelimited`
version lies in `P encBits ⊆ 𝒞`, and hardwiring `α` puts the language in `𝒞`. -/
theorem PPoly_subset_of_P_subset_of_advice {𝒞 : Set (Language Bool)}
    (hP : P encBits ⊆ 𝒞)
    (hadv : ∀ {L M : Language Bool}, M ∈ 𝒞 → ∀ α : ℕ → List Bool,
      PolynomiallyBounded (fun n => (α n).length) →
      (∀ x, x ∈ L ↔ delimit (α x.length) ++ x ∈ M) → L ∈ 𝒞) :
    PPoly ⊆ 𝒞 := by
  intro L hL
  obtain ⟨α, hα, A, ⟨f, hf, hAf⟩, hLA⟩ := PPoly_subset_PAdvice hL
  let g : List Bool → Bool := fun z => f (undelimit z, dropDelimited z)
  have hg : ComputableInPolyTime g encBits encBool := hf.comp (by fun_prop)
  let M : Language Bool := {z | g z = true}
  have hM : M ∈ 𝒞 := hP ⟨g, hg, fun _ => Iff.rfl⟩
  refine hadv hM α hα fun x => ?_
  rw [hLA x, hAf (α x.length, x)]
  change f (α x.length, x) = true ↔
    f (undelimit (delimit (α x.length) ++ x), dropDelimited (delimit (α x.length) ++ x)) = true
  rw [undelimit_delimit_append, dropDelimited_delimit_append]

/-- **Generic nonuniform `PH` quantifier elimination.** If `𝒞 ⊆ PPoly`, `𝒞` is closed under
hardwiring polynomially long advice, and `NP encBits ⊆ 𝒞`, then every problem in `PH enc` (for any
instance encoding `enc`) agrees along `enc` with some language in `𝒞`. -/
theorem exists_mem_of_mem_PH_of_NP_subset_of_advice {𝒞 : Set (Language Bool)}
    (hsub : 𝒞 ⊆ PPoly)
    (hadv : ∀ {L M : Language Bool}, M ∈ 𝒞 → ∀ α : ℕ → List Bool,
      PolynomiallyBounded (fun n => (α n).length) →
      (∀ x, x ∈ L ↔ delimit (α x.length) ++ x ∈ M) → L ∈ 𝒞)
    (hNP : NP encBits ⊆ 𝒞)
    {α : Type} {enc : α ↪ List Bool} {A : Set α} (hA : A ∈ PH enc) :
    ∃ L ∈ 𝒞, ∀ a, a ∈ A ↔ enc a ∈ L := by
  have hNP_PPoly : NP encBits ⊆ PPolyOn encBits := fun B hB =>
    mem_PPolyOn_encBits_iff.2 (hsub (hNP hB))
  have hP_𝒞 : P encBits ⊆ 𝒞 :=
    (P_subset_SigmaP_zero.trans (SigmaP_one ▸ SigmaP_subset_SigmaP_succ 0)).trans hNP
  obtain ⟨L, hLP, hAL⟩ := PH_subset_PPolyOn_of_NP_subset_PPoly hNP_PPoly hA
  exact ⟨L, PPoly_subset_of_P_subset_of_advice hP_𝒞 hadv hLP, hAL⟩

/-- **Nonuniform quantifier elimination for `TC0Wires` (arbitrary encoding)**:
if `NP encBits ⊆ TC0Wires`, then `PH enc ⊆ TC0WiresOn enc` for every encoding `enc`. -/
theorem PH_subset_TC0WiresOn_of_NP_subset_TC0Wires {α : Type} {enc : α ↪ List Bool}
    (hNP : NP encBits ⊆ TC0Wires) :
    PH enc ⊆ TC0WiresOn enc :=
  fun _ hA => exists_mem_of_mem_PH_of_NP_subset_of_advice
    (TC0Wires_subset_NC_one.trans (NC_subset_PPoly 1))
    (fun hM α hα h => ConstDepthWires.of_advice Unbounded.toExt hM α hα h) hNP hA

/-- **Nonuniform quantifier elimination for `NC i` (arbitrary encoding)**:
if `NP encBits ⊆ NC i`, then `PH enc ⊆ NCOn i enc` for every `i` and encoding `enc`. -/
theorem PH_subset_NCOn_of_NP_subset_NC {α : Type} {enc : α ↪ List Bool} (i : ℕ)
    (hNP : NP encBits ⊆ NC i) :
    PH enc ⊆ NCOn i enc :=
  fun _ hA => exists_mem_of_mem_PH_of_NP_subset_of_advice
    (NC_subset_PPoly i)
    (fun hM α hα h => NC.of_advice hM α hα h) hNP hA

end Cslib.Complexity
