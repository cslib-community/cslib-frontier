/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.StretchDepthBarrier.Compression
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Black-Box `FP^{NP}` Depth Lower Bounds for Range Avoidance Stretch Amplification

Combines the range-union compression theorem (`exists_liveSet_rangeUnion_card_le`) with
`NPOracleTree` witness locking (`NPOracleTree.exists_locked_eval`) to diagonalize against any
black-box `FP^{NP}` Range Avoidance stretch-amplification reduction and derive general,
minimal-stretch (`N = n + 1`), and doubling-stretch (`N = 2 * n`) depth lower bounds following
[Korten2026Stretch].

## Main results

* `Cslib.Complexity.RangeAvoidance.exists_oracle_defeating_npOracleReduction`: oracle
  diagonalization defeating any `NPOracleTree` reduction above `stretchBound`.
* `Cslib.Complexity.RangeAvoidance.avoid_stretch_depth_lb`, `avoid_stretch_depth_lb_explicit`:
  general stretch-depth upper bound `M < stretchBound m d N n'`.
* `Cslib.Complexity.RangeAvoidance.avoid_depth_lb_minimal_stretch`: minimal-stretch (`N = n + 1`,
  `M ≥ 2 * m`) depth lower bound `n' < 4 * d * (n + 1 - n')`.
* `Cslib.Complexity.RangeAvoidance.avoid_depth_lb_doubling_stretch`: doubling-stretch (`N = 2 * n`,
  `M ≥ m ^ 2`) depth lower bound `m < 2 ^ (2 * d + 1) ∧ Nat.log 2 m ≤ 2 * d`.

## References

* [O. Korten, *Tight Depth Lower Bounds for Stretch Amplification*][Korten2026Stretch]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib Finset

/-! ### Arithmetic Parameter-Regime Helpers -/

/-- Helper relating `Nat.clog 2` to the live-set sampling inequality
`16 * max T n * q * 2 ^ n' ≤ 2 ^ n`. -/
private theorem liveSet_budget_of_clog_lt {n q T : ℕ}
    (h : Nat.clog 2 (16 * max T n * q) < n) :
    1 ≤ n - Nat.clog 2 (16 * max T n * q) ∧
      16 * max T n * q * 2 ^ (n - Nat.clog 2 (16 * max T n * q)) ≤ 2 ^ n := by
  refine ⟨by omega, ?_⟩
  have hclog : 16 * max T n * q ≤ 2 ^ Nat.clog 2 (16 * max T n * q) :=
    Nat.le_pow_clog (by decide) _
  calc 16 * max T n * q * 2 ^ (n - Nat.clog 2 (16 * max T n * q))
      ≤ 2 ^ Nat.clog 2 (16 * max T n * q) * 2 ^ (n - Nat.clog 2 (16 * max T n * q)) :=
        Nat.mul_le_mul_right _ hclog
    _ = 2 ^ (Nat.clog 2 (16 * max T n * q) + (n - Nat.clog 2 (16 * max T n * q))) :=
        (pow_add 2 _ _).symm
    _ = 2 ^ n := by rw [Nat.add_sub_cancel' (le_of_lt h)]

/-- Pure arithmetic helper deriving `n' < 4 * d * (n + 1 - n')` from the stretch inequality
`(M : ℝ) < stretchBound m d (n + 1) n'` in the minimal-stretch (`N = n + 1`, `2 * m ≤ M`) regime.
See `avoid_depth_lb_minimal_stretch` for the composed Range Avoidance depth lower bound. -/
private theorem depth_lb_minimal_stretch_of_lt_stretchBound {n m M d n' : ℕ}
    (hm : 1 ≤ m) (hM : 2 * m ≤ M) (hov : 2 * (stretchOverhead d + 1) ≤ m)
    (hn' : 1 ≤ n') (hn'_le : n' ≤ n)
    (hbound : (M : ℝ) < stretchBound m d (n + 1) n') :
    n' < 4 * d * (n + 1 - n') := by
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfactor : ((m + stretchOverhead d + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (m : ℝ) := by
    have h1 : 2 * (m + stretchOverhead d + 1) ≤ 3 * m := by omega
    have h2 : (2 : ℝ) * ((m + stretchOverhead d + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h1
    linarith
  have hMreal : 2 * (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow_gt : (4 / 3 : ℝ) < (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by
    dsimp only [stretchBound] at hbound
    have hpow_nonneg : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by positivity
    have h1 : 2 * (m : ℝ) < (3 / 2 : ℝ) * (m : ℝ) * (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d := by
      have h2 := mul_le_mul_of_nonneg_right hfactor hpow_nonneg
      linarith
    nlinarith
  have hstep_le : ((n + 1 : ℕ) : ℝ) / (n' : ℝ) ≤
      Real.exp (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ)) := by
    have heq : ((n + 1 : ℕ) : ℝ) / (n' : ℝ) = ((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : n' ≤ n + 1)]
      field_simp [hn'pos.ne']
      ring
    rw [heq]
    exact Real.add_one_le_exp _
  have hpow_exp : (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤
      Real.exp ((d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) := by
    calc (((n + 1 : ℕ) : ℝ) / (n' : ℝ)) ^ d
        ≤ (Real.exp (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) hstep_le d
      _ = Real.exp ((d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) := by
          rw [← Real.exp_natCast_mul]
  have hexp_gt : (4 / 3 : ℝ) < Real.exp ((d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ))) :=
    lt_of_lt_of_le hpow_gt hpow_exp
  have hlog_lt : Real.log (4 / 3 : ℝ) < (d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ)) := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 4 / 3) hexp_gt
    rwa [Real.log_exp] at h
  have hlog43 : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
    have he1 : Real.exp 1 < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos 1) he1
    rw [Real.log_exp, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hreal_final : (n' : ℝ) < 4 * (d : ℝ) * ((n + 1 - n' : ℕ) : ℝ) := by
    have hlt : (1 / 4 : ℝ) < (d : ℝ) * (((n + 1 - n' : ℕ) : ℝ) / (n' : ℝ)) :=
      lt_trans hlog43 hlog_lt
    rw [mul_div_assoc', lt_div_iff₀ hn'pos] at hlt
    linarith
  exact_mod_cast hreal_final

/-- Pure arithmetic helper deriving `m < 2 ^ (2 * d + 1)` and `Nat.log 2 m ≤ 2 * d` from the
stretch inequality `(M : ℝ) < stretchBound m d (2 * n) n'` in the doubling-stretch
(`N = 2 * n`, `m ^ 2 ≤ M`) regime. See `avoid_depth_lb_doubling_stretch` for the composed Range
Avoidance depth lower bound. -/
private theorem depth_lb_doubling_stretch_of_lt_stretchBound {n m M d n' : ℕ}
    (hm : 1 ≤ m) (hM : m ^ 2 ≤ M) (hov : stretchOverhead d + 1 ≤ m)
    (hn' : 1 ≤ n') (hn'_half : n ≤ 2 * n')
    (hbound : (M : ℝ) < stretchBound m d (2 * n) n') :
    m < 2 ^ (2 * d + 1) ∧ Nat.log 2 m ≤ 2 * d := by
  have hn'pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hratio : ((2 * n : ℕ) : ℝ) / (n' : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hn'pos]
    have h1 : 2 * n ≤ 4 * n' := by omega
    have h2 : ((2 * n : ℕ) : ℝ) ≤ 4 * (n' : ℝ) := by exact_mod_cast h1
    linarith
  have hfactor : ((m + stretchOverhead d + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have h1 : m + stretchOverhead d + 1 ≤ 2 * m := by omega
    exact_mod_cast h1
  have hMreal : (m : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hM
  have hlt_real : (m : ℝ) ^ 2 < 2 * (m : ℝ) * (4 : ℝ) ^ d := by
    dsimp only [stretchBound] at hbound
    have hpow : (((2 * n : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤ (4 : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) hratio d
    have h1 : ((m + stretchOverhead d + 1 : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) / (n' : ℝ)) ^ d ≤
        (2 * (m : ℝ)) * (4 : ℝ) ^ d :=
      mul_le_mul hfactor hpow (by positivity) (by positivity)
    linarith
  have hm_lt_real : (m : ℝ) < (2 : ℝ) * (4 : ℝ) ^ d := by nlinarith
  have hm_lt_nat : m < 2 * 4 ^ d := by exact_mod_cast hm_lt_real
  have hpow_eq : 2 * 4 ^ d = 2 ^ (2 * d + 1) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← pow_mul, pow_succ']
  rw [hpow_eq] at hm_lt_nat
  refine ⟨hm_lt_nat, ?_⟩
  have hlt_log := Nat.log_lt_of_lt_pow (by omega : m ≠ 0) hm_lt_nat
  omega

/-! ### Black-Box `Avoid` / `FP^{NP}` Depth Lower Bounds -/

/-- **Oracle Diagonalization Defeating Any Black-Box `FP^{NP}` Range-Avoidance Stretch Reduction**
([Korten2026Stretch]):
For a `d`-round `StretchOracleCircuit n N m M d q` `H` (`q ≥ 1`, `n < N`, oracle
`G : OracleFn n N`) and an adaptive `T`-query witness-width-`w` `NP^G` reduction
`R : BitString M → NPOracleTree n N w T`, whenever `stretchBound m d N n' ≤ M` and
`16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n` (`1 ≤ n'`), there exist an oracle `G : OracleFn n N`
and a valid non-range string `y ∉ H.rangeSet G` such that `(R y).eval G` lies in `Set.range G` (so
`R` fails to solve Range Avoidance for `G`). -/
theorem exists_oracle_defeating_npOracleReduction {n N m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n N m M d q)
    (R : BitString M → NPOracleTree n N w T)
    (hq : 1 ≤ q) (hn' : 1 ≤ n') (hnN : n < N)
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hM : stretchBound m d N n' ≤ (M : ℝ)) :
    ∃ (G : OracleFn n N) (y : BitString M),
      y ∉ H.rangeSet G ∧ ∃ u : BitString n, G u = (R y).eval G := by
  let G₀ : OracleFn n N := fun _ _ => false
  obtain ⟨P, hPcard, hUcard⟩ := exists_liveSet_rangeUnion_card_le H G₀ hq
    (Nat.succ_pos _) hn' hnN hD_le
  have hU_lt : (rangeUnionOverLiveSet H G₀ P).card < (Finset.univ : Finset (BitString M)).card := by
    have h1 : (2 : ℝ) ^ (stretchBound m d N n' - 2) ≤ (2 : ℝ) ^ ((M : ℝ) - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have h2 : (2 : ℝ) ^ ((M : ℝ) - 2) = (2 : ℝ) ^ M / 4 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      norm_num
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hlt_real : ((rangeUnionOverLiveSet H G₀ P).card : ℝ) < (2 : ℝ) ^ M := by
      have hle : ((rangeUnionOverLiveSet H G₀ P).card : ℝ) ≤ (2 : ℝ) ^ M / 4 :=
        hUcard.trans (h1.trans_eq h2)
      linarith
    have hlt_nat : (rangeUnionOverLiveSet H G₀ P).card < 2 ^ M := by exact_mod_cast hlt_real
    simpa [BitString] using hlt_nat
  obtain ⟨y, -, hyNotU⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_lt
  obtain ⟨P', G₁, z, hP'sub, hP'1, hG₁out, heval⟩ :=
    (R y).exists_locked_eval G₀ P hPcard
  obtain ⟨uStar, huStar⟩ := Finset.card_pos.mp hP'1
  let Gstar : OracleFn n N := Function.update G₁ uStar z
  have hGstar_out_P' : AgreesOutside P' G₁ Gstar := fun u huNotP' => by
    have hne : u ≠ uStar := fun h => huNotP' (h ▸ huStar)
    simp [Gstar, Function.update_of_ne hne]
  have hGstar_out_P : AgreesOutside P G₀ Gstar := fun u huNotP => by
    have huNotP' : u ∉ P' := fun h => huNotP (hP'sub h)
    rw [hGstar_out_P' u huNotP', hG₁out u huNotP]
  refine ⟨Gstar, y, ?_, uStar, ?_⟩
  · intro hyG
    exact hyNotU (mem_rangeUnionOverLiveSet.mpr ⟨Gstar, hGstar_out_P, hyG⟩)
  · rw [heval Gstar hGstar_out_P']
    simp [Gstar]

/-- **Black-Box Range Avoidance Depth Lower Bound (`FP^{NP}` Reductions)**
([Korten2026Stretch]):
If a `d`-round `StretchOracleCircuit n N m M d q` `H` (`q ≥ 1`, `n < N`) admits a valid black-box
`FP^{NP}` reduction `R : BitString M → NPOracleTree n N w T` mapping every non-range string
`y ∉ H.rangeSet G` to a non-range string `(R y).eval G ∉ Set.range G` for every oracle
`G : OracleFn n N`, then `(M : ℝ) < stretchBound m d N n'` for every effective width `n' ≥ 1` with
`16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n`. -/
theorem avoid_stretch_depth_lb {n N m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n N m M d q)
    (R : BitString M → NPOracleTree n N w T)
    (hq : 1 ≤ q) (hn' : 1 ≤ n') (hnN : n < N)
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hvalid : ∀ (G : OracleFn n N) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    (M : ℝ) < stretchBound m d N n' := by
  by_contra hge
  push Not at hge
  obtain ⟨G, y, hyNot, u, hu⟩ :=
    exists_oracle_defeating_npOracleReduction H R hq hn' hnN hD_le hge
  exact hvalid G y hyNot u hu

/-- Explicit logarithmic-slack form of `avoid_stretch_depth_lb` ([Korten2026Stretch]), instantiating
`n' = n - ⌈log₂(16 * max (T * w + 1) n * q)⌉` for `H : StretchOracleCircuit n N m M d q` and
`R : BitString M → NPOracleTree n N w T`. -/
theorem avoid_stretch_depth_lb_explicit {n N m M d q T w : ℕ}
    (H : StretchOracleCircuit n N m M d q)
    (R : BitString M → NPOracleTree n N w T)
    (hq : 1 ≤ q) (hnN : n < N)
    (hclog : Nat.clog 2 (16 * max (T * w + 1) n * q) < n)
    (hvalid : ∀ (G : OracleFn n N) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    (M : ℝ) < stretchBound m d N (n - Nat.clog 2 (16 * max (T * w + 1) n * q)) := by
  obtain ⟨hn', hD_le⟩ := liveSet_budget_of_clog_lt hclog
  exact avoid_stretch_depth_lb H R hq hn' hnN hD_le hvalid

/-- **Black-Box Range Avoidance Depth Lower Bound for Minimal Stretch (`N = n + 1`, `M ≥ 2 * m`)**
([Korten2026Stretch]):
If a `d`-round `StretchOracleCircuit n (n + 1) m M d q` `H` (`q ≥ 1`, `m ≥ 1`, `2 * m ≤ M`,
`2 * (stretchOverhead d + 1) ≤ m`) admits a valid black-box `FP^{NP}` reduction
`R : BitString M → NPOracleTree n (n + 1) w T` relative to every minimal-stretch oracle
`G : OracleFn n (n + 1)`, then `n' < 4 * d * (n + 1 - n')` for every `n' ≥ 1` satisfying
`16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n`. Choosing `n' = n - O(log(n * q * T * w))` yields
`d = Ω(n / log(n * q * T * w))`. -/
theorem avoid_depth_lb_minimal_stretch {n m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n (n + 1) m M d q)
    (R : BitString M → NPOracleTree n (n + 1) w T)
    (hq : 1 ≤ q) (hm : 1 ≤ m) (hM : 2 * m ≤ M)
    (hov : 2 * (stretchOverhead d + 1) ≤ m)
    (hn' : 1 ≤ n')
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hvalid : ∀ (G : OracleFn n (n + 1)) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    n' < 4 * d * (n + 1 - n') :=
  depth_lb_minimal_stretch_of_lt_stretchBound hm hM hov hn'
    (lt_of_sixteen_mul_pow_le hq (Nat.succ_pos _) hD_le).le
    (avoid_stretch_depth_lb H R hq hn' (Nat.lt_succ_self n) hD_le hvalid)

/-- Doubling-stretch specialization (`N = 2 * n`, `M ≥ m ^ 2`) of `avoid_stretch_depth_lb`
([Korten2026Stretch]):
if a `d`-round `StretchOracleCircuit n (2 * n) m M d q` `H` (`q ≥ 1`, `n ≥ 1`, `m ≥ 1`, `m ^ 2 ≤ M`,
`stretchOverhead d + 1 ≤ m`) admits a valid black-box `FP^{NP}` reduction
`R : BitString M → NPOracleTree n (2 * n) w T` relative to every doubling oracle
`G : OracleFn n (2 * n)`, then `m < 2 ^ (2 * d + 1)` and `Nat.log 2 m ≤ 2 * d` whenever
`1 ≤ n'`, `n ≤ 2 * n'`, and `16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n`.
Note: no formalized circuit in this file inhabits the `m ^ 2 ≤ M` regime (formalized doubling
witnesses cover only `d ≤ 2`). -/
theorem avoid_depth_lb_doubling_stretch {n m M d q T w n' : ℕ}
    (H : StretchOracleCircuit n (2 * n) m M d q)
    (R : BitString M → NPOracleTree n (2 * n) w T)
    (hq : 1 ≤ q) (hn : 1 ≤ n) (hm : 1 ≤ m) (hM : m ^ 2 ≤ M)
    (hov : stretchOverhead d + 1 ≤ m)
    (hn' : 1 ≤ n') (hn'_half : n ≤ 2 * n')
    (hD_le : 16 * max (T * w + 1) n * q * 2 ^ n' ≤ 2 ^ n)
    (hvalid : ∀ (G : OracleFn n (2 * n)) (y : BitString M),
      y ∉ H.rangeSet G → ∀ u : BitString n, G u ≠ (R y).eval G) :
    m < 2 ^ (2 * d + 1) ∧ Nat.log 2 m ≤ 2 * d :=
  depth_lb_doubling_stretch_of_lt_stretchBound hm hM hov hn' hn'_half
    (avoid_stretch_depth_lb H R hq hn' (by omega) hD_le hvalid)

end Cslib.Complexity.RangeAvoidance
