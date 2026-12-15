/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CoeffExpansion
public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Core
public import CslibFrontier.Foundations.Algebra.Negacyclic

import CslibFrontier.Probability.Product.Reindex

/-!
# EpochPIR Composition Correctness and Rotated-Secret Key Symmetry

Composes the EpochPIR layers of `EpochPIR.Hints` and `EpochPIR.Core` with
`RLWE.CoeffExpansion` and establishes key-symmetry invariance under `negacyclicRev`:

1. **Rotated-secret key symmetry** (`NegacyclicRevInvariant`, `negacyclicRevInvariant_uniform`,
   `negacyclicRevInvariant_of_signInvariant_pi`): characterizes secret laws over
   `Negacyclic (ZMod q) d` that are invariant under `negacyclicRev` (uniform secrets, and i.i.d.
   secrets with a sign-symmetric coefficient law).
2. **Composition correctness** (`padSecret`, `epochPIR_colSelect_phase_and_noise_le`,
   `epochPIR_compose_correct`, `epochPIR_cmux_correct`): composes `CoeffExpansion.expand`,
   `hintProduct`, `roundHint` / `roundAns` (over `epochAnswer`), `colSelect`, and any `RowSelector`
   satisfying `RowSelector.CorrectWithNoiseBound` (in particular `cmuxRowSelector`) for signed
   secrets across `B` blocks and `m_col` columns, retrieving `D bStar lStar jStar` at every epoch
   query `k`.

## Scope and modeling boundaries

* **Correctness and key symmetry only**: this module proves `negacyclicRev`-invariance for secret
  laws and end-to-end phase/noise correctness for composed `EpochPIR[Col, Row]` and
  `EpochPIR[Col, cmuxRowSelector]` given valid keys/ciphertexts (`ksks`, `ct_s`, `q_row`) in
  support. The adaptive `ModuleLWE` / `RowSelector` advantage-bound reductions
  (`colAdaptiveLWEDist`, `epochPIRComposeLWEDist`, `epochPIRComposeRowDist`), their word-level
  `IsPPT` certificates, and asymptotic `DecisionModuleLWEWith` security are deferred to a follow-up
  tracked in `#5293`.
* **No primary-source internal locators**: Background references below were not inspected for
  internal PDF theorem/section locators, and no `CslibFrontierResults/` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.NegacyclicRevInvariant`: secret-law invariance under
  negacyclic coefficient reversal `negacyclicRev`.
* `Cslib.Crypto.Protocols.PIR.Computational.padSecret`: zero-padding of a signed secret
  `s : Negacyclic ℤ (2 ^ m)` to `2 ^ m'` coefficients.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.negacyclicRevInvariant_uniform`,
  `Cslib.Crypto.Protocols.PIR.Computational.negacyclicRevInvariant_of_signInvariant_pi`:
  `negacyclicRev`-invariance for uniform secrets and i.i.d. sign-symmetric secrets.
* `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_colSelect_phase_and_noise_le`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_compose_correct`,
  `Cslib.Crypto.Protocols.PIR.Computational.epochPIR_cmux_correct`: correctness of composed
  `EpochPIR[Col, Row]` and `EpochPIR[Col, cmuxRowSelector]` for signed secrets.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

open scoped BigOperators

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Negacyclic Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion
  Cslib.Crypto.RLWE.InspiRING Probability

/-! ## Section 1: Rotated-Secret Key Symmetry -/

/-- Secret-law invariance under the negacyclic coefficient reversal `negacyclicRev`:
holds for uniform secrets and for i.i.d. laws with a sign-symmetric coefficient law. -/
@[expose] def NegacyclicRevInvariant {d q : ℕ}
    (secretLaw : PMF (Negacyclic (ZMod q) d)) : Prop :=
  secretLaw.map (fun s => negacyclicRev s.coeffs) = secretLaw

/-- Uniform secrets on `Negacyclic (ZMod q) d` are `negacyclicRev`-invariant. -/
theorem negacyclicRevInvariant_uniform {d q : ℕ} [NeZero q] :
    NegacyclicRevInvariant (PMF.uniformOfFintype (Negacyclic (ZMod q) d)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv
    (Negacyclic.coeffsEquiv.trans (negacyclicRevEquiv (ZMod q) d))

/-- An i.i.d. coefficient law `μ` with `μ.map Neg.neg = μ` induces a `negacyclicRev`-invariant
distribution on `Negacyclic (ZMod q) d`. -/
theorem negacyclicRevInvariant_of_signInvariant_pi {d q : ℕ} [NeZero q] {μ : PMF (ZMod q)}
    (hμ : μ.map Neg.neg = μ) :
    NegacyclicRevInvariant
      ((Cslib.Probability.PMF.pi fun _ : Fin d => μ).map Negacyclic.ofCoeffs) := by
  let flip : Fin d → ZMod q → ZMod q := fun i x => if i.val = 0 then x else -x
  have hσ0 (j : Fin d) : (negacyclicRevFinEquiv d j).val = 0 ↔ j.val = 0 := by
    by_cases h : j.val = 0
    · simp [h]
    · rw [negacyclicRevFinEquiv_val_ne_zero h]
      omega
  have hfac : (fun f : Fin d → ZMod q => negacyclicRev (Negacyclic.ofCoeffs f).coeffs) =
      Negacyclic.ofCoeffs ∘ (fun g i => flip i (g i)) ∘
        (fun f i => f (negacyclicRevFinEquiv d i)) := by
    funext f
    ext j
    conv_lhs =>
      rw [Negacyclic.coeffs_ofCoeffs, ← negacyclicRevFinEquiv_involutive d j,
        coeffs_negacyclicRev_revFin f (negacyclicRevFinEquiv d j)]
    simp only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, flip, hσ0]
  unfold NegacyclicRevInvariant
  rw [PMF.map_comp]
  dsimp only [Function.comp_def]
  rw [hfac, ← PMF.map_comp, ← PMF.map_comp,
    Cslib.Probability.PMF.pi_map_comp_equiv μ (negacyclicRevFinEquiv d),
    ← Cslib.Probability.PMF.pi_map]
  refine congrArg (PMF.map _) (congrArg Cslib.Probability.PMF.pi (funext fun i => ?_))
  by_cases h0 : i.val = 0
  · simp only [flip, h0, ↓reduceIte]
    exact PMF.map_id μ
  · simp only [flip, h0, ↓reduceIte]
    exact hμ

/-! ## Section 2: Composition Correctness -/

/-- Zero-padding of a signed secret `s ∈ ℤ[X]/(X^{2^m} + 1)` to `2^{m'}` coefficients: coefficient
`i` is `s_i` for `i < 2^m` and `0` otherwise. The packed query ciphertext `ct_s` encrypts it. -/
@[expose] def padSecret {m m' : ℕ} (s : Negacyclic ℤ (2 ^ m)) : Negacyclic ℤ (2 ^ m') :=
  Negacyclic.ofCoeffs fun i => if h : i.val < 2 ^ m then s.coeffs ⟨i.val, h⟩ else 0

/-- Phase identity and `colSelectNoiseBound` bound for the composed `expand → hintProduct →
roundHint / roundAns → colSelect` stage on every block `b : Fin B`, for a signed secret `s_int`
packed into `ct_s` by `padSecret` and a database with `m_col` columns. -/
theorem epochPIR_colSelect_phase_and_noise_le
    {B m m' m_col Q q r p b_dec ℓ B_ksk B_0 B_s B_De : ℕ} (hm : m ≤ m') [NeZero q]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec)) (hr_dvd : 2 ^ r ∣ q) (hp_dvd : p ∣ q / 2 ^ r)
    (z : Negacyclic (ZMod Q) (2 ^ m'))
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (ksks : ExpandKey m m' Q ℓ) (hksk : IsExpandKey hm b_dec z ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase z =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (padSecret (m' := m') s_int) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin B → Fin (2 ^ m') → Fin m_col → ZMod p)
    (H : Fin B → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (jStar : Fin m_col) (e_k : Fin m_col → ℤ)
    (he_De : ∀ (b : Fin B) (i : Fin (2 ^ m')),
      |∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c| ≤ B_De)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p) :
    let W := fun b : Fin B => hintProduct (expand hm b_dec ksks ct_s) (roundHint r q H) b k
    let ans' := roundAns r q (epochAnswer q p s_int D H e_k jStar k)
    ∀ b : Fin B, ∃ e_Col : Negacyclic ℤ (2 ^ m'),
      (colSelect (ans' b) (W b)).phase z =
        (BFV.delta Q p : ZMod Q) •
          castPoly (q := Q) (BFV.plainLift (Negacyclic.ofCoeffs fun i => D b i jStar)) +
          castPoly e_Col ∧
      ∀ i : Fin (2 ^ m'), |e_Col.coeffs i| ≤ colSelectNoiseBound (q / 2 ^ r) Q
        (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
        (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
          (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) := by
  intro W ans' b
  have hq' : 0 < q / 2 ^ r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hr_dvd) (by positivity)
  let : NeZero (q / 2 ^ r) := ⟨hq'.ne'⟩
  let : NeZero Q := ⟨fun h => by simp [h] at hQ_odd⟩
  have hK_ex : ∀ j : Fin (2 ^ m), ∃ ϵ_j : Negacyclic ℤ (2 ^ m'),
      (expand hm b_dec ksks ct_s j).phase z =
        (BFV.delta Q (q / 2 ^ r) : ZMod Q) •
          algebraMap (ZMod Q) (Negacyclic (ZMod Q) (2 ^ m')) (s_int.coeffs j : ZMod Q) +
          castPoly ϵ_j ∧
      ∀ i : Fin (2 ^ m'), |ϵ_j.coeffs i| ≤
        ((2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk) : ℕ) : ℤ) := by
    intro j
    obtain ⟨ϵ_j, hph, hbd⟩ := expand_phase_and_noise_le (q := q / 2 ^ r) hm hQ_odd b_dec hQ_dec z
      ksks hksk ct_s (castPoly (q := Q) (padSecret (m' := m') s_int)) e_0
      (fun i hi => by simp [padSecret, not_lt.mpr hi]) hct_s he0 j
    refine ⟨ϵ_j, ?_, hbd⟩
    simpa [padSecret] using hph
  choose ϵ hK_ph hK_bd using hK_ex
  obtain ⟨ϵ_W, hW_ph, hW_bd⟩ := hintProduct_phase_and_noise_le z s_int hs_bd
    (expand hm b_dec ksks ct_s) ϵ hK_ph hK_bd (roundHint r q H) b k
  obtain ⟨η, hη_mod, -, hη_bd⟩ := hintRounding_error_le hr_dvd hp_dvd s_int D H e_k he_De jStar k
  exact colSelect_phase_and_noise_le hp_dvd z (W b)
    (fun i => roundHint r q H b i ⬝ᵥ epochSecret (castPoly (q := q / 2 ^ r) s_int) k)
    ϵ_W hW_ph hW_bd (ans' b) (fun i => D b i jStar) (η b) (hη_mod b) (hη_bd b) hη_le

/-- Composition correctness of `EpochPIR[Col, Row]`: composes `CoeffExpansion.expand`,
`hintProduct`, `roundHint` / `roundAns`, `colSelect`, and any `RowSelector` satisfying
`CorrectWithNoiseBound B_in`. For a signed secret packed by `padSecret`, whenever the column
selector noise `colSelectNoiseBound` is at most `B_in`, every supported row-selector key and query
retrieves `D bStar lStar jStar` at every epoch query `k`. -/
theorem epochPIR_compose_correct
    {B m m' m_col Q q r p b_dec ℓ B_ksk B_0 B_s B_De B_in : ℕ} (hm : m ≤ m') [NeZero q]
    (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec)) (hr_dvd : 2 ^ r ∣ q) (hp_dvd : p ∣ q / 2 ^ r)
    (Row : RowSelector (2 ^ m') Q p B) (hRow : Row.CorrectWithNoiseBound B_in)
    (sk_row : Row.SecretKey) (ek_row : Row.EvalKey)
    (hsk : (sk_row, ek_row) ∈ (ProbComp.eval Row.keyGen).support)
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (ksks : ExpandKey m m' Q ℓ) (hksk : IsExpandKey hm b_dec (Row.rlweSecret sk_row) ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase (Row.rlweSecret sk_row) =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (padSecret (m' := m') s_int) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin B → Fin (2 ^ m') → Fin m_col → ZMod p)
    (H : Fin B → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (bStar : Fin B) (lStar : Fin (2 ^ m')) (jStar : Fin m_col)
    (e_k : Fin m_col → ℤ)
    (he_De : ∀ (b : Fin B) (i : Fin (2 ^ m')),
      |∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c| ≤ B_De)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hB_in : colSelectNoiseBound (q / 2 ^ r) Q
      (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
      (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
        (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) ≤ B_in)
    (q_row : Row.Query)
    (hq_row : q_row ∈ (ProbComp.eval (Row.query sk_row ek_row (bStar, lStar))).support) :
    let W := fun b : Fin B => hintProduct (expand hm b_dec ksks ct_s) (roundHint r q H) b k
    let ans' := roundAns r q (epochAnswer q p s_int D H e_k jStar k)
    Row.decode sk_row (bStar, lStar) (Row.select ek_row q_row fun b => colSelect (ans' b) (W b)) =
      D bStar lStar jStar := by
  intro W ans'
  have hC := epochPIR_colSelect_phase_and_noise_le hm hQ_odd hQ_dec hr_dvd hp_dvd
    (Row.rlweSecret sk_row) s_int hs_bd ksks hksk ct_s e_0 hct_s he0 D H k jStar e_k he_De hη_le
  choose e_Col hC_ph hC_bd using hC
  simpa using hRow sk_row ek_row hsk bStar lStar q_row hq_row
    (fun b => Negacyclic.ofCoeffs fun i => D b i jStar) _ e_Col hC_ph
    (fun b i => (hC_bd b i).trans (Int.ofNat_le.mpr hB_in))

/-- Correctness of `EpochPIR[Col, cmuxRowSelector]`: `epochPIR_compose_correct` instantiated with
`cmuxRowSelector`, whose `CorrectWithNoiseBound` is `cmuxRowSelector_correct`. -/
theorem epochPIR_cmux_correct
    {m m' v m_col Q q r p b_dec ℓ qA qB B_rgsw B_z B_ksk B_0 B_s B_De : ℕ} (hm : m ≤ m')
    [NeZero Q] [NeZero q] (hQ_odd : Odd Q) (hQ_dec : Q ≤ 2 ^ (ℓ * b_dec))
    (hr_dvd : 2 ^ r ∣ q) (hp_dvd : p ∣ q / 2 ^ r) (hqA : 0 < qA) (hqB : 0 < qB)
    (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m')))
    (hz : ∀ z_int ∈ (ProbComp.eval zSamp).support, ∀ i : Fin (2 ^ m'), |z_int.coeffs i| ≤ B_z)
    (he : ∀ e_int ∈ (ProbComp.eval eSamp).support, ∀ i : Fin (2 ^ m'), |e_int.coeffs i| ≤ B_rgsw)
    (s_int : Negacyclic ℤ (2 ^ m)) (hs_bd : ∀ j : Fin (2 ^ m), |s_int.coeffs j| ≤ B_s)
    (hη_le : hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs) ≤
      (q / 2 ^ r) / p)
    (hnoise :
      2 * p * (colSelectNoiseBound (q / 2 ^ r) Q
          (hintRoundingNoiseBound r B_De (∑ t : Fin (2 ^ m), (s_int.coeffs t).natAbs))
          (hintProductNoiseBound (2 ^ m) (2 ^ m') (q / 2 ^ r) Q B_s
            (2 ^ m * B_0 + (2 ^ m - 1) * (ℓ * 2 ^ m' * (2 ^ b_dec - 1) * B_ksk))) +
        cmuxRowNoiseBound (2 ^ m') v b_dec ℓ B_rgsw Q qA qB B_z) + 2 * (p - 1) * (Q % p) < Q)
    (z_int : Negacyclic ℤ (2 ^ m'))
    (hsk : (z_int, ()) ∈
      (ProbComp.eval (cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp).keyGen).support)
    (ksks : ExpandKey m m' Q ℓ) (hksk : IsExpandKey hm b_dec (castPoly (q := Q) z_int) ksks B_ksk)
    (ct_s : Ciphertext (2 ^ m') Q) (e_0 : Negacyclic ℤ (2 ^ m'))
    (hct_s : ct_s.phase (castPoly (q := Q) z_int) =
      queryScale (q / 2 ^ r) Q m • castPoly (q := Q) (padSecret (m' := m') s_int) + castPoly e_0)
    (he0 : ∀ i : Fin (2 ^ m'), |e_0.coeffs i| ≤ B_0)
    (D : Fin (2 ^ v) → Fin (2 ^ m') → Fin m_col → ZMod p)
    (H : Fin (2 ^ v) → Fin (2 ^ m') → Fin (2 ^ m) → ZMod q)
    (k : Fin (2 ^ m)) (bStar : Fin (2 ^ v)) (lStar : Fin (2 ^ m')) (jStar : Fin m_col)
    (e_k : Fin m_col → ℤ)
    (he_De : ∀ (b : Fin (2 ^ v)) (i : Fin (2 ^ m')),
      |∑ c : Fin m_col, ((D b i c).val : ℤ) * e_k c| ≤ B_De)
    (q_row : (cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp).Query)
    (hq_row : q_row ∈ (ProbComp.eval
      ((cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp).query z_int ()
        (bStar, lStar))).support) :
    let Row := cmuxRowSelector m' v Q p b_dec ℓ qA qB zSamp eSamp
    let W := fun b : Fin (2 ^ v) => hintProduct (expand hm b_dec ksks ct_s) (roundHint r q H) b k
    let ans' := roundAns r q (epochAnswer q p s_int D H e_k jStar k)
    Row.decode z_int (bStar, lStar) (Row.select () q_row fun b => colSelect (ans' b) (W b)) =
      D bStar lStar jStar := by
  have hq' : 0 < q / 2 ^ r := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hr_dvd) (Nat.two_pow_pos r)
  let : NeZero p := ⟨(Nat.pos_of_dvd_of_pos hp_dvd hq').ne'⟩
  exact epochPIR_compose_correct hm hQ_odd hQ_dec hr_dvd hp_dvd _
    (cmuxRowSelector_correct m' v Q p b_dec ℓ qA qB B_rgsw B_z _ hQ_dec hqA hqB zSamp eSamp hz he
      hnoise)
    z_int () hsk s_int hs_bd ksks hksk ct_s e_0 hct_s he0 D H k bStar lStar jStar e_k he_De hη_le
    le_rfl q_row hq_row

end Cslib.Crypto.Protocols.PIR.Computational
