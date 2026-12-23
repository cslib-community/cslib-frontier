/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityCells
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityUpperBound
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityWindow
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.AcceptCountLength
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import Mathlib.Data.Finsupp.Encodable

/-!
# One stage of the oracle where `⊕P^{PP}` is not contained in `PP^{⊕P}`

A `Cslib.Complexity.ParityClaim` collects the machines that a membership of the tally language
`Cslib.Complexity.xorMajorityLanguage A` in `PP^B` with `B ∈ ⊕P^A` provides: a machine `M` that
decides the language by majority with the oracle `B` and a certificate length `p`, and a machine
`Q` with a certificate length `r` that counts the accepted certificates with the oracle `A`, whose
parity decides `B`. The claim holds for `A` when they do so
(`Cslib.Complexity.ParityClaim.Holds`).

The main result is the stage of the diagonalization: any oracle `A₀` whose words have length at
most `m` extends to an oracle `A₁` fixed up to some length `ℓ` such that every oracle that agrees
with `A₁` up to length `ℓ` refutes the claim (`Cslib.Complexity.ParityClaim.exists_stage`). The
stage chooses a level `m'` so large that the window step
(`Cslib.Complexity.exists_assignment_not_majority`) applies, and fills its cells with the assignment
that it provides.

## References

* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Problem 5.5
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Cslib.BitString Filter

/-- **Locality of the count of `M`**: languages that agree on the words of length at most `s`
give the same count of certificates, when `s` bounds the requests of `Q` to the oracle on the
words that `M` asks about. -/
private theorem ppCount_congr_of_agree (M Q : ClockedOracleMachine) (r : Polynomial ℕ) (n t T s : ℕ)
    (hT : M.clock (2 * n + 1 + t) ≤ T) (hs : Q.clock (2 * T + 1 + r.eval T) ≤ s)
    {A A' : Set (List Bool)} (h : ∀ v : List Bool, v.length ≤ s → (v ∈ A ↔ v ∈ A')) :
    ppCount M (parityLanguage Q r A) n t = ppCount M (parityLanguage Q r A') n t := by
  refine acceptCount_congr_of_length fun w hw => ?_
  have hu : (encProd encUnary encBits (n, w)).length = 2 * n + 1 + t := by
    simp [hw]
  refine ClockedOracleMachine.interpret_accept_congr_of_agree M _ (fun y hy => ?_)
  have hyT : y.length ≤ T := hy.trans (hu ▸ hT)
  change Odd (acceptCount (fun a : List Bool × List Bool =>
      Q.acceptsWith A (encProd encBits encBits a)) y (r.eval y.length)) ↔
    Odd (acceptCount (fun a : List Bool × List Bool =>
      Q.acceptsWith A' (encProd encBits encBits a)) y (r.eval y.length))
  rw [acceptCount_congr_of_length (W := fun a : List Bool × List Bool =>
    Q.acceptsWith A' (encProd encBits encBits a)) fun w' hw' => ?_]
  have hv : (encProd encBits encBits (y, w')).length = 2 * y.length + 1 + r.eval y.length := by
    simp [hw']
  refine ClockedOracleMachine.interpret_accept_congr_of_agree Q _ (fun v hv' => ?_)
  refine h v (hv'.trans ((Q.monotone_clock ?_).trans hs))
  have := Polynomial.eval_mono r hyT
  omega

/-- The machines that a membership of the tally language in `PP^B`, with `B` in `⊕P^A`, provides:
a machine `M` and a certificate length `p` for the majority decision relative to `B`, and a
machine `Q` and a certificate length `r` for the parity count relative to `A` that decides
`B`. -/
structure ParityClaim where
  /-- The machine deciding the tally language by majority, relative to `B`. -/
  M : ClockedOracleMachine
  /-- The machine counting the certificates of `B`, relative to `A`. -/
  Q : ClockedOracleMachine
  /-- The certificate length of `M`. -/
  p : Polynomial ℕ
  /-- The certificate length of `Q`. -/
  r : Polynomial ℕ

private instance : Countable (Polynomial ℕ) :=
  Function.Injective.countable (f := AddMonoidAlgebra.coeff (R := ℕ) (M := ℕ))
    fun p q h => by
      cases p
      cases q
      simp only at h
      rw [h]

instance : Countable ParityClaim :=
  Function.Injective.countable
    (f := fun D : ParityClaim => (D.M, D.Q, D.p, D.r))
    fun D D' h => by
      cases D
      cases D'
      simpa using h

namespace ParityClaim

variable (D : ParityClaim)

/-- The claim holds for the oracle `A`: the machine `M`, with the language of the machine `Q` as
oracle, decides the tally language by majority of its `p m` certificates. -/
def Holds (A : Set (List Bool)) : Prop :=
  ∀ m, m ∈ xorMajorityLanguage A ↔
    2 ^ D.p.eval m < 2 * ppCount D.M (parityLanguage D.Q D.r A) m (D.p.eval m)

/-- The longest request of `M` on level `m`. -/
def reachM (m : ℕ) : ℕ := D.M.clock (2 * m + 1 + D.p.eval m)

/-- The longest request of `Q` to the oracle `A` on level `m`. -/
def reachQ (m : ℕ) : ℕ := D.Q.clock (2 * D.reachM m + 1 + D.r.eval (D.reachM m))

@[fun_prop] theorem polynomiallyBounded_reachM : PolynomiallyBounded D.reachM := by
  unfold reachM
  fun_prop

@[fun_prop] theorem polynomiallyBounded_reachQ : PolynomiallyBounded D.reachQ := by
  unfold reachQ
  fun_prop

/-- **The window is large enough eventually**: the bound of the window step holds for all large
levels, since the clocks are polynomial and the number of cells in a block is exponential. -/
private theorem eventually_small : ∀ᶠ m in atTop,
    (2 : ℝ) ^ D.p.eval m *
      (4 * ((D.reachM m * D.reachQ m : ℕ) : ℝ) / √((levelSize m : ℕ) : ℝ)) ^ levelSize m < 1 := by
  have h1 : ∀ᶠ m in atTop, 64 * (D.reachM m * D.reachQ m) ^ 2 < 2 ^ m := by
    have : PolynomiallyBounded fun m => 64 * (D.reachM m * D.reachQ m) ^ 2 := by fun_prop
    exact this.eventually_lt_two_pow
  have h2 : ∀ᶠ m in atTop, D.p.eval m + 1 < 2 ^ m := by
    have : PolynomiallyBounded fun m => D.p.eval m + 1 := by fun_prop
    exact this.eventually_lt_two_pow
  filter_upwards [h1, h2] with m h1 h2
  set d : ℝ := ((D.reachM m * D.reachQ m : ℕ) : ℝ) with hd
  have hK : 2 ^ m ≤ levelSize m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    change 2 ^ m ≤ 2 * (2 ^ m - 1) + 1
    omega
  have hKpos : (0 : ℝ) < (levelSize m : ℕ) := by
    have : 1 ≤ levelSize m := by omega
    exact_mod_cast this
  have hsq : 8 * d ≤ √((levelSize m : ℕ) : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1' : (64 * d ^ 2 : ℝ) < 2 ^ m := by
      rw [hd]
      exact_mod_cast h1
    have h3 : (2 : ℝ) ^ m ≤ (levelSize m : ℕ) := by exact_mod_cast hK
    calc (8 * d) ^ 2 = 64 * d ^ 2 := by ring
      _ ≤ _ := by linarith
  have hsqrt : 0 < √((levelSize m : ℕ) : ℝ) := Real.sqrt_pos.2 hKpos
  have hd0 : 0 ≤ d := by positivity
  have hle : 4 * d / √((levelSize m : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hsqrt]
    linarith
  calc (2 : ℝ) ^ D.p.eval m * (4 * d / √((levelSize m : ℕ) : ℝ)) ^ levelSize m
      ≤ (2 : ℝ) ^ D.p.eval m * (1 / 2) ^ levelSize m := by
        gcongr
    _ = 2 ^ D.p.eval m / 2 ^ levelSize m := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        exact pow_lt_pow_right₀ (by norm_num) (by omega)

open Classical in
/-- **One stage of the diagonalization.** Any oracle `A₀` whose words have length at most `m₀`
extends to an oracle `A₁` of words of length at most `ℓ`, equal to `A₀` up to length `m₀`, such that
every oracle that agrees with `A₁` up to length `ℓ` refutes the claim: the stage fills the cells
of a large level with the assignment that defeats the machine `M`. -/
theorem exists_stage (A₀ : Set (List Bool)) (m₀ : ℕ) (hA₀ : ∀ w ∈ A₀, w.length ≤ m₀) :
    ∃ (A₁ : Set (List Bool)) (ℓ : ℕ), m₀ ≤ ℓ ∧ (∀ w ∈ A₁, w.length ≤ ℓ) ∧
      (∀ w : List Bool, w.length ≤ m₀ → (w ∈ A₁ ↔ w ∈ A₀)) ∧
      ∀ A : Set (List Bool), (∀ v : List Bool, v.length ≤ ℓ → (v ∈ A ↔ v ∈ A₁)) →
        ¬ D.Holds A := by
  obtain ⟨m, hm₀, hsmall⟩ := ((eventually_ge_atTop m₀).and D.eventually_small).exists
  obtain ⟨a, ha⟩ := exists_assignment_not_majority (k := levelSize m) (mm := 2 ^ m - 1)
    (by change 1 ≤ 2 * (2 ^ m - 1) + 1; omega) (cellWord_injective m) A₀ D.M D.Q D.r m
    (D.p.eval m) (D.reachM m) (D.reachQ m)
    le_rfl le_rfl hsmall
  have hlen : ∀ c, (cellWord m c).length = 3 * (m + 1) + 1 := length_cellWord m
  refine ⟨cellOracle (cellWord m) A₀ a, max (3 * (m + 1) + 1) (D.reachQ m), by omega, ?_, ?_, ?_⟩
  · rintro w (⟨c, rfl, -⟩ | ⟨-, hw⟩)
    · rw [hlen]
      exact le_max_left _ _
    · exact (hA₀ w hw).trans (by omega)
  · intro w hw
    have hnot : w ∉ Set.range (cellWord m) := fun ⟨c, hc⟩ => by
      rw [← hc, hlen] at hw
      omega
    exact mem_cellOracle_of_notMem_range a hnot
  · intro A hA hHolds
    have hm := hHolds m
    have hfun : (fun c => decide (cellWord m c ∈ A)) = a := funext fun c => by
      have h1 := hA (cellWord m c) (by rw [hlen]; exact le_max_left _ _)
      have h2 := cell_mem_cellOracle (cellWord_injective m) A₀ a c
      by_cases hc : a c = true
      · simp [h1.mpr (h2.mpr hc), hc]
      · have : cellWord m c ∉ A := fun hm' => hc (h2.mp (h1.mp hm'))
        simp [this, hc]
    have hxor : m ∈ xorMajorityLanguage A ↔ xorMajority (levelSize m) (levelSize m) a = true := by
      simp only [xorMajorityLanguage, Set.mem_ofPred_eq]
      rw [hfun]
    have hcount := ppCount_congr_of_agree D.M D.Q D.r m (D.p.eval m) (D.reachM m) (D.reachQ m)
      le_rfl le_rfl (A := A) (A' := cellOracle (cellWord m) A₀ a)
      fun v hv => hA v (hv.trans (le_max_right _ _))
    exact ha (hxor.symm.trans (hm.trans (by rw [hcount])))

end ParityClaim

open Classical in
/-- **The oracle refuting every claim.** Assembling the blocks of the stages of
`Cslib.Complexity.ParityClaim.exists_stage` along an enumeration of the claims. -/
theorem exists_oracle_not_holds : ∃ A : Set (List Bool), ∀ D : ParityClaim, ¬ D.Holds A := by
  let oracle (b : ℕ → Set (List Bool)) : Set (List Bool) := {w | w ∈ b w.length}
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (ι := ParityClaim)
    (Block := fun _ => Set (List Bool)) (fun _ => ∅) (fun D b => ¬ D.Holds (oracle b))
    fun D b m hbm => by
      have hA₀ : ∀ w ∈ oracle b, w.length ≤ m := fun w hw => by
        by_contra h
        have := hbm w.length (by omega)
        change w ∈ b w.length at hw
        rw [this] at hw
        exact hw
      obtain ⟨A₁, ℓ, hmℓ, hlen, hagree, hstage⟩ := D.exists_stage (oracle b) m hA₀
      refine ⟨ℓ, fun n => if n ≤ m then b n else {w | w ∈ A₁ ∧ w.length = n}, ?_, ?_, ?_⟩
      · intro n hn
        have hnm : ¬ n ≤ m := by omega
        simp only [hnm, ite_false]
        ext w
        constructor
        · rintro ⟨hw, rfl⟩
          have := hlen w hw
          omega
        · intro hw
          exact absurd hw (Set.notMem_empty w)
      · intro n hn
        simp only [hn, ite_true]
      · intro c hc
        refine hstage (oracle c) fun v hv => ?_
        have hcv := hc v.length hv
        change v ∈ c v.length ↔ v ∈ A₁
        rw [hcv]
        by_cases hvm : v.length ≤ m
        · simp only [hvm, ite_true]
          exact (hagree v hvm).symm
        · simp only [hvm, ite_false]
          exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  exact ⟨oracle b, hb⟩

/-- **A relativized containment provides the machines of a claim.** If the tally language lies in
`PP^B` with `B ∈ ⊕P^A`, then the claim holds for `A`. -/
theorem exists_parityClaim_holds {A B : Set (List Bool)}
    (hL : xorMajorityLanguage A ∈ PPWithOracle B encUnary)
    (hB : B ∈ ParityPWithOracle A encBits) : ∃ D : ParityClaim, D.Holds A := by
  classical
  obtain ⟨p, V, hV, hdec⟩ := hL
  obtain ⟨f, ⟨r, V', hV', hf⟩, hBf⟩ := hB
  obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV
  obtain ⟨Q, hQ⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV'
  have hBeq : B = parityLanguage Q r A := by
    ext y
    rw [hBf y, hf y]
    change _ ↔ Odd (acceptCount (fun a : List Bool × List Bool =>
      Q.acceptsWith A (encProd encBits encBits a)) y (r.eval y.length))
    rw [acceptCount_congr (V := V') (W := fun a : List Bool × List Bool =>
      Q.acceptsWith A (encProd encBits encBits a)) (fun w => (hQ (y, w)).symm)]
    simp
  refine ⟨⟨M, Q, p, r⟩, fun m => ?_⟩
  have h := hdec m
  have hlen : (encUnary m).length = m := by simp
  rw [hlen] at h
  rw [h, ← hBeq]
  have : acceptCount V m (p.eval m) = ppCount M B m (p.eval m) :=
    acceptCount_congr (fun w => (hM (m, w)).symm) _
  rw [this]

end Cslib.Complexity
