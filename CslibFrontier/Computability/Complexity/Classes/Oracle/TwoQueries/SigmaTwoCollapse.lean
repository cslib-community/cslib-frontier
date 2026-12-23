/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.HardTable
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.WinWin
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Parameters
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProofSystem
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Sigma2Form
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.PH.OracleNP
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# `Σ₂ ⊆ P^{NP}` from the two-queries hypothesis

[Fortnow2026, Section 6]. Assume `P^{NP[1]} = P^{NP[2]}`. Then `P^{NP} = P^{NP[1]}` and
`PH = S₂P ⊆ ZPP^{NP}` [Theorem 2: Buhrman and Fortnow; Cai], and it suffices to show `Σ₂ ⊆ P^{NP}`.
For `A ∈ Σ₂` with `x ∈ A ⇔ ∃ y, f (x, y) ∉ SAT`, the algorithm is: (1) if one of the `NP`
predicates `T₀`, `T₁` of Lemma 8 holds, output the bit; (2) otherwise run the algorithm of the
win-win Lemma 10 (`WinWin`) on `x`, a bound `h` and a power of two `L` with `h ^ d ≤ L ≤ h ^ (2 d)`,
and ask the final `NP` question that its outcome gives: the value of `A (x)`, or
`∃ y, V (u, f (x, y)) = 0` for a gap `u`, or `∃ y, V* (f (x, y)) = 0` where `V*` runs the verifier
of Corollary 9 on the outputs of the generator `F (z*, ·)` of Theorem 3, for the hard truth table
`z*`.

The result is conditional on the published theorems that are not in the library: Theorem 2 (the
hypotheses `PNPCollapse`, which gives the two-queries hypothesis `P^{NP[2]} ⊆ P^{NP[1]}`
(`PNPCollapse.twoQueryHypothesis`), and `Σ₂ ⊆ ZPP^{NP}`), Lemma 10 (`WinWin`, Section 5) and
Theorem 3 (`HardTablePRG`).

## Main results

* `Cslib.Complexity.TwoQueries.sigma_two_subset_PNP`: `Σ₂ ⊆ P^{NP}`, assuming the hypotheses above.
* `Cslib.Complexity.TwoQueries.sigma_two_subset_PNPOne`: `Σ₂ ⊆ P^{NP[1]}`, by `PNPCollapse`.
* `Cslib.Complexity.TwoQueries.PH_eq_PNPOne`: **Theorem 1**, `PH = P^{NP[1]}`, under the same
  hypotheses.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime Cslib

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- The last `NP` question of the algorithm of Section 6, on the outcome `o` of the win-win
algorithm (the first two bits say which case holds), a witness `y`, and the seed test `s`. -/
private def finalCheck (V : Str × Str → Bool) (f : Str × Str → Str) (s : Str → Str → Str → Bool)
    (x : Str) (o : Bool × Bool × Str) (y : Str) : Bool :=
  (!o.1 && o.2.1) || (o.1 && !o.2.1 && !V (o.2.2, f (x, y))) ||
    (o.1 && o.2.1 && !s x o.2.2 (f (x, y)))

private theorem finalCheck_mem_NP {V : Str × Str → Bool} {f : Str × Str → Str}
    {s : Str → Str → Str → Bool} {ℓ : Polynomial ℕ}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    (hf : ComputableInPolyTime f (encProd encBits encBits) encBits)
    (hs : ComputableInPolyTime (fun t : Str × Str × Str => s t.1 t.2.1 t.2.2)
      (encProd encBits (encProd encBits encBits)) encBool) :
    {w : Str × Bool × Bool × Str | ∃ y : Str, y.length = ℓ.eval w.1.length ∧
      finalCheck V f s w.1 w.2 y = true} ∈
      NP (encProd encBits (encProd encBool (encProd encBool encBits))) := by
  have _ := unary_eval ℓ
  have hBP : {u : (Str × Bool × Bool × Str) × Str |
      u.2.length = ℓ.eval u.1.1.length ∧ finalCheck V f s u.1.1 u.1.2 u.2 = true} ∈
      P (encProd (encProd encBits (encProd encBool (encProd encBool encBits))) encBits) := by
    refine ⟨fun u => decide (u.2.length = ℓ.eval u.1.1.length) &&
      finalCheck V f s u.1.1 u.1.2 u.2, ?_, fun u => by simp⟩
    unfold finalCheck
    polytime
  have h := mem_NP_setOf_exists_mem (enc := encProd encBits (encProd encBool
    (encProd encBool encBits))) Decoder.bits (P_subset_NP hBP) ℓ
  convert h using 1
  ext w
  simp only [Set.mem_ofPred_eq, encBits_apply]
  refine exists_congr fun y => ?_
  constructor
  · rintro ⟨hy, hP⟩
    refine ⟨hy ▸ eval_mono_of_le ℓ ?_, hy, hP⟩
    enc_len
  · rintro ⟨-, hy, hP⟩
    exact ⟨hy, hP⟩

/-- **The oracle algorithm of Section 6 from its pieces.** Let `T₀`, `T₁` be `NP` predicates that
decide `A` where they hold, and `alg` an oracle algorithm, run on `(x, h x, L x)` for
polynomial-time `h` and `L` in unary, whose outcome lies in an `NP` set `Fset` exactly when
`x ∈ A`, whenever neither predicate holds. Then `A` is in `P^{NP}`: it is decided by
`T₁ ∪ (T₀ᶜ ∩ T₁ᶜ ∩ {x | (x, alg (x, h x, L x)) ∈ Fset})`. -/
private theorem mem_PWithOracle_of_outcome {A : Set Str} {T : Bool → Set Str}
    {Fset : Set (Str × Bool × Bool × Str)} {alg : Str × ℕ × ℕ → Bool × Bool × Str}
    {h L : Str → ℕ} (hT : ∀ b, T b ∈ NP encBits) (hTA : ∀ b, ∀ x ∈ T b, x ∈ A ↔ b = true)
    (hF : Fset ∈ NP (encProd encBits (encProd encBool (encProd encBool encBits))))
    (halg : ComputableInPolyTimeWithOracle 𝒮 alg (encProd encBits (encProd encUnary encUnary))
      (encProd encBool (encProd encBool encBits)))
    (hh : ComputableInPolyTime h encBits encUnary) (hL : ComputableInPolyTime L encBits encUnary)
    (hcorrect : ∀ x, x ∉ T false → x ∉ T true → ((x, alg (x, h x, L x)) ∈ Fset ↔ x ∈ A)) :
    A ∈ PWithOracle 𝒮 encBits := by
  -- everything in `NP` is in `P^{NP}`
  have hNPo : ∀ {α : Type} {enc : α ↪ List Bool} {L : Set α}, L ∈ NP enc →
      L ∈ PWithOracle 𝒮 enc := fun h =>
    PWithOracleQueries_subset_PWithOracle (NP_subset_PWithOracleQueries_image_SAT _ h)
  have hFx : {x : Str | (x, alg (x, h x, L x)) ∈ Fset} ∈ PWithOracle 𝒮 encBits := by
    obtain ⟨g, hg, hgF⟩ := hNPo hF
    have hin : ComputableInPolyTime (fun x : Str => (x, h x, L x)) encBits
        (encProd encBits (encProd encUnary encUnary)) :=
      ComputableInPolyTime.prod ComputableInPolyTime.id' (hh.prod hL)
    have hout : ComputableInPolyTimeWithOracle 𝒮 (fun x : Str => (x, alg (x, h x, L x))) encBits
        (encProd encBits (encProd encBool (encProd encBool encBits))) :=
      ComputableInPolyTimeWithOracle.prod
        (ComputableInPolyTime.id'.computableInPolyTimeWithOracle 𝒮)
        (halg.comp (hin.computableInPolyTimeWithOracle 𝒮))
    exact ⟨fun x => g (x, alg (x, h x, L x)), hg.comp hout, fun x => hgF _⟩
  have hAeq : A = T true ∪ ((T false)ᶜ ∩ (T true)ᶜ ∩ {x | (x, alg (x, h x, L x)) ∈ Fset}) := by
    ext x
    by_cases h1 : x ∈ T true
    · simp only [Set.mem_union, h1, true_or, iff_true]
      exact (hTA true x h1).mpr rfl
    · by_cases h0 : x ∈ T false
      · have := hTA false x h0
        simp only [Set.mem_union, h1, h0, Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false,
          false_and, or_self, iff_false]
        simpa using this
      · simp only [Set.mem_union, h1, h0, Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true,
          true_and, false_or, Set.mem_ofPred_eq]
        exact (hcorrect x h0 h1).symm
  rw [hAeq]
  exact union_mem_PWithOracle (hNPo (hT true)) (inter_mem_PWithOracle
    (inter_mem_PWithOracle (compl_mem_PWithOracle (hNPo (hT false)))
      (compl_mem_PWithOracle (hNPo (hT true)))) hFx)

/-- **`Σ₂ ⊆ P^{NP}` under the two-queries hypothesis** [Fortnow2026, Section 6].

This is conditional on the published results that are not proved here: `PNPCollapse`,
`Σ₂ ⊆ ZPP^{NP}` (both parts of Theorem 2, due to Buhrman and Fortnow and to [Cai2007]), `WinWin`
(Lemma 10 of the paper) and `HardTablePRG` (Theorem 3 of the paper). -/
theorem sigma_two_subset_PNP (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    SigmaP 2 encBits ⊆ PWithOracle 𝒮 encBits := by
  intro A hA
  obtain ⟨ℓ, m, f, hf, hflen, hfA⟩ := sigma_two_normal_form hA
  obtain ⟨E, V, hE, hEs, hV, hVs, hVc⟩ := gap_decoding HP.twoQueryHypothesis
  obtain ⟨rl, q, T, hq, hqlen, hT, hTA, hsamp⟩ := sampling HP hE hEs (HZ hA) m
  obtain ⟨d₀, hd⟩ := HW E hE hEs A (SigmaP_subset_PSPACE 2 hA)
  obtain ⟨d, hd1, hdd⟩ : ∃ d : ℕ, 1 ≤ d ∧ d₀ ≤ d := ⟨max d₀ 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨hmin, alg, halg, hspec⟩ := hd d hdd
  obtain ⟨a, b, F, ha, hF, k₀, hPRG⟩ := HG (4 * d) (by omega)
  obtain ⟨c, a', hc⟩ := exists_complexity_requestTest_le rl hV hq
  -- one polynomial bounding everything that the parameters have to dominate
  let Wp : Polynomial ℕ :=
    .C c * (2 * .X + 1 + m + 1) ^ a' + rl.comp (2 * .X + 1 + m) + hmin + m + 8
  have hWp : ∀ n, c * (2 * n + 1 + m.eval n + 1) ^ a' ≤ Wp.eval n ∧
      rl.eval (2 * n + 1 + m.eval n) ≤ Wp.eval n ∧ hmin.eval n ≤ Wp.eval n ∧
      m.eval n ≤ Wp.eval n ∧ 8 ≤ Wp.eval n := fun n => by
    simp only [Wp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
      Polynomial.eval_comp]
    omega
  obtain ⟨S, hSge, hWS, hSlen, hTwo, hLpt, hseedpt, hbudget⟩ :=
    exists_parameters (W := fun n => Wp.eval n) (by fun_prop) k₀ d a b
  -- the parameters: `S = s (n)`, `k = d S`, `N = 2 ^ k`, `h = 2 ^ (a S)` and `L = 2 ^ (a k)`
  have hSk : ∀ n, S n ≤ d * S n := fun n => Nat.le_mul_of_pos_left _ hd1
  have hSh : ∀ n, S n ≤ S n * a := fun n => Nat.le_mul_of_pos_right _ ha
  have hhd : ∀ n, (2 ^ (S n * a)) ^ d = 2 ^ (d * S n * a) := fun n => by
    rw [← pow_mul]
    congr 1
    ring
  have hhd2 : ∀ n, 2 ^ (d * S n * a) ≤ (2 ^ (S n * a)) ^ (2 * d) := fun n =>
    (hhd n).symm.le.trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have hcorrect : ∀ x : Str, x ∉ T false → x ∉ T true →
      ((x, alg (x, 2 ^ (S x.length * a), d * S x.length * a)) ∈
        {w : Str × Bool × Bool × Str | ∃ y : Str, y.length = ℓ.eval w.1.length ∧
          finalCheck V f (fun x zs z => seedTest F V q (b * (d * S x.length))
            (rl.eval x.length) x zs z) w.1 w.2 y = true} ↔ x ∈ A) := by
    intro x hx0 hx1
    simp only [Set.mem_ofPred_eq]
    have hWx := hWp x.length
    have hSx := hWS x.length
    have hkN : 2 ^ S x.length ≤ 2 ^ (d * S x.length) :=
      Nat.pow_le_pow_right Nat.two_pos (hSk _)
    obtain ⟨hval, hgap, hhard⟩ := hspec x (2 ^ (S x.length * a)) (d * S x.length * a)
      (hWx.2.2.1.trans (hSx.trans (Nat.pow_le_pow_right Nat.two_pos (hSh _)))) (hhd _).le
      (hhd2 _)
    generalize alg (x, 2 ^ (S x.length * a), d * S x.length * a) = o at hval hgap hhard ⊢
    obtain ⟨o1, o2, u⟩ := o
    have hex : ∃ y : Str, y.length = ℓ.eval x.length :=
      ⟨List.replicate (ℓ.eval x.length) false, List.length_replicate⟩
    cases o1 <;> cases o2
    · -- the value is `false`
      have h := hval rfl
      simp only [Bool.false_eq_true, false_iff] at h
      simp [finalCheck, h]
    · -- the value is `true`
      have h := hval rfl
      simp only [true_iff] at h
      simp [finalCheck, h, hex]
    · -- a gap
      obtain ⟨hlen, hu1, hu2⟩ := hgap rfl rfl
      have hmh : m.eval x.length ≤ 2 ^ (S x.length * a) :=
        hWx.2.2.2.1.trans (hSx.trans (Nat.pow_le_pow_right Nat.two_pos (hSh _)))
      rw [hfA x]
      refine exists_congr fun y => and_congr_right fun hy => ?_
      have h := hVc u (f (x, y)) hu1 hu2 ((hflen x y hy).trans (hmh.trans hlen))
      have h2 : V (u, f (x, y)) = false ↔ f (x, y) ∉ 𝒮 := by rw [← Bool.not_eq_true, h]
      simpa [finalCheck] using h2
    · -- a hard truth table
      obtain ⟨hulen, hhardu⟩ := hhard rfl rfl
      have hSgex := hSge x.length
      have hk0 : k₀ ≤ d * S x.length := le_trans (by omega) (hSk _)
      have hk3 : 3 ≤ d * S x.length := le_trans (by omega) (hSk _)
      have hhu : ∀ t : ℕ, t ^ (4 * d) ≤ 2 ^ (d * S x.length * a) →
          HardTable (d * S x.length * a) t u := fun t ht => by
        refine hhardu t ?_
        rw [← hhd x.length, pow_mul] at ht
        exact (Nat.pow_le_pow_iff_left (by omega)).mp ht
      obtain ⟨hlenF, hfool⟩ := hPRG (d * S x.length) hk0 u hulen hhu
      rw [hfA x]
      refine exists_congr fun y => and_congr_right fun hy => ?_
      have hz := hflen x y hy
      have hrlk : rl.eval x.length ≤ 2 ^ (d * S x.length) :=
        ((eval_mono_of_le rl (by omega : x.length ≤ 2 * x.length + 1 + m.eval x.length)).trans
          hWx.2.1).trans (hSx.trans hkN)
      have hCc : complexity interpretation (single fun y' : BitString (2 ^ (d * S x.length)) =>
          V (q (x, (List.ofFn y').take (rl.eval x.length)), f (x, y))) ≤ 2 ^ (d * S x.length) := by
        refine (hc x (f (x, y)) _ ?_).trans ?_
        · exact ((eval_mono_of_le rl (by omega : 2 * x.length + 1 + (f (x, y)).length ≤
            2 * x.length + 1 + m.eval x.length)).trans hWx.2.1).trans (hSx.trans hkN)
        · exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) a')).trans
            (hWx.1.trans (hSx.trans hkN))
      have hseed := seedTest_eq_true_iff (F := F) (V := V) (q := q)
        (m := b * (d * S x.length)) (r := rl.eval x.length) (k := d * S x.length) (x := x)
        (zs := u) (z := f (x, y))
        (C := fun y' => V (q (x, (List.ofFn y').take (rl.eval x.length)), f (x, y)))
        (fun _ => rfl) hk3 hrlk hlenF
        (hfool (fun y' => V (q (x, (List.ofFn y').take (rl.eval x.length)), f (x, y))) hCc)
        (fun u' h => hVs _ _ h)
        (sampling_decode hVs hVc (m := m.eval x.length) (rl := rl.eval x.length) (x := x)
          (fun r => hqlen x r) (hsamp x hx0 hx1) hz).2
      have h2 : seedTest F V q (b * (d * S x.length)) (rl.eval x.length) x u (f (x, y)) = false ↔
          f (x, y) ∉ 𝒮 := by rw [← Bool.not_eq_true, hseed]
      simpa [finalCheck] using h2
  -- the algorithm and the final check are computed in polynomial time
  have hST := computableInPolyTime_seedTest (F := F) (V := V) (q := q)
    (m := fun n => b * (d * S n)) (r := fun n => rl.eval n) hF hV hq hseedpt (unary_eval rl)
    hbudget
  refine mem_PWithOracle_of_outcome (h := fun x => 2 ^ (S x.length * a))
    (L := fun x => d * S x.length * a) hT hTA
    (finalCheck_mem_NP (ℓ := ℓ) (s := fun x zs z =>
      seedTest F V q (b * (d * S x.length)) (rl.eval x.length) x zs z) hV hf hST) halg hTwo
    hLpt hcorrect

/-- **`Σ₂ ⊆ P^{NP[1]}` under the two-queries hypothesis** [Fortnow2026, Section 6].

Conditional on the same published results as `sigma_two_subset_PNP`: the hypothesis `PNPCollapse`
(`P^{NP} ⊆ P^{NP[1]}`) turns the oracle algorithm into one with a single request. -/
theorem sigma_two_subset_PNPOne (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    SigmaP 2 encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits :=
  (sigma_two_subset_PNP HP HZ HW HG).trans HP

/-- **Theorem 1 of [Fortnow2026]: `P^{NP[1]} = P^{NP[2]}` collapses the polynomial hierarchy to
`P^{NP[1]}`.**

This is conditional on the published results that are not proved here, which the hypotheses state:
Theorem 2 of the paper (`PNPCollapse`, which gives the two-queries hypothesis, and
`Σ₂ ⊆ ZPP^{NP}`), Lemma 10 (`WinWin`) and Theorem 3 (`HardTablePRG`). The hypotheses give
`Σ₂ ⊆ P^{NP[1]}` by `sigma_two_subset_PNPOne`; since `P^{NP[1]} ⊆ P^{NP} ⊆ Σ₂ ∩ Π₂`, the
hierarchy collapses to `Σ₂`, which is `P^{NP[1]}`. -/
theorem PH_eq_PNPOne (HP : PNPCollapse)
    (HZ : SigmaP 2 encBits ⊆ ZPPNP encBits) (HW : WinWin) (HG : HardTablePRG) :
    PH encBits = PWithOracleQueries 𝒮 (fun _ => 1) encBits := by
  have hS2 := sigma_two_subset_PNP HP HZ HW HG
  have hP2 : PWithOracle 𝒮 encBits ⊆ SigmaP 2 encBits ∩ PiP 2 encBits :=
    PWithOracle_subset_SigmaP_two_inter_PiP_two image_SAT_mem_NP
  have hPi : PiP 2 encBits = SigmaP 2 encBits := by
    refine (PiP_eq_SigmaP_of_PiP_subset_SigmaP fun A hA => ?_)
    have h := compl_mem_SigmaP_iff.mpr (hP2 (hS2 (compl_mem_SigmaP_iff.mpr hA))).2
    simpa only [compl_compl] using h
  rw [PH_eq_SigmaP_of_PiP_encBits_eq_SigmaP (by norm_num) hPi]
  refine Set.Subset.antisymm (sigma_two_subset_PNPOne HP HZ HW HG) fun A hA => ?_
  exact (hP2 (PWithOracleQueries_subset_PWithOracle hA)).1

end Cslib.Complexity.TwoQueries
