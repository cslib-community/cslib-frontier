/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BlumGoldwasser.Scheme
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.GoldreichLevin.Reduction
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT

/-!
# Goldreich–Levin hard-core bit for Rabin squaring on Blum moduli

This module proves that for any Blum-modulus generator `gen : BlumGen` whose prime factors have
at least `n` bits at security parameter `n`, the inner product `listDot mask s.bits` is a
hard-core predicate for Rabin squaring `s ↦ s ^ 2 mod N` on uniform quadratic residues
`s ← uniformQR d`, directly under the existing standard `Cslib.Crypto.RabinOneWay` assumption
(and hence under `Cslib.Crypto.FactoringHard`).

For any uniform strict-PPT parity predictor `P` on `((N, y), mask)`, extracting a deterministic
seeded evaluator via `IsPPTOn.exists_seeded_evaluator` yields a uniform strict-PPT Rabin inverter
`rabinGLInverter` built directly from `GoldreichLevin.wordCandidates` and `rabinCheckCandidates`.
For every fixed modulus `N = d.p * d.q`, quadratic residue `s`, and saved coin tape,
`GoldreichLevin.invertFixed_success_ge_half` applies pointwise to the `|N|`-bit representation
`toBitString |N| s.val` of `s`, and the dyadic sampling law of `rabinInversionGame` is within
`5 / 2 ^ n` of uniform quadratic-residue squaring (`advantage_rabinSample_qr_le`).

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.encRabinPredictorInput`: input encoding `(1ⁿ, ((N, y), mask))`.
* `Cslib.Crypto.BlumGoldwasser.uniformQR`: uniform distribution on quadratic residues modulo `d`.
* `Cslib.Crypto.BlumGoldwasser.rabinParityGame`: the parity-prediction game on uniform quadratic
  residues modulo Blum integers drawn from `gen`.
* `Cslib.Crypto.BlumGoldwasser.rabinGLInverter`: the uniform strict-PPT Goldreich–Levin Rabin
  inverter.

## Main results

* `Cslib.Crypto.BlumGoldwasser.uniform_units_map_sq`,
  `Cslib.Crypto.BlumGoldwasser.uniformQR_map_sq`: squaring sends uniform units to uniform quadratic
  residues and preserves uniform quadratic residues.
* `Cslib.Crypto.BlumGoldwasser.advantage_rabinSample_qr_le`: the dyadic Rabin challenge law is
  within `5 / 2 ^ n` of uniform quadratic-residue squaring.
* `Cslib.Crypto.BlumGoldwasser.isPPTOn_rabinGLInverter`: uniform strict-PPT certificate for
  `rabinGLInverter`.
* `Cslib.Crypto.BlumGoldwasser.RabinOneWay.negligible_rabinParityGame`: `RabinOneWay` implies
  negligible parity-prediction bias.

## References

* O. Goldreich and L. Levin, *A Hard-Core Predicate for All One-Way Functions*, STOC 1989.
* M. Blum and S. Goldwasser, *An Efficient Probabilistic Public-Key Encryption Scheme Which Hides
  All Partial Information*, CRYPTO 1984.
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM GoldreichLevin
open scoped ENNReal NNReal

/-- Input encoding `(1ⁿ, ((N, y), mask))` for a Rabin parity predictor. -/
abbrev encRabinPredictorInput : (ℕ × (ℕ × ℕ) × List Bool) ↪ List Bool :=
  encProd encUnary (encProd (encProd encNat encNat) encBits)

/-! ### Fixed-width bit representations and inner products -/

/-- `L`-bit little-endian vector representation of a natural number `a`, zero-padded. -/
@[expose] def toBitString (L a : ℕ) : BitString L :=
  fun i => a.bits.getD i.val false

/-- Zero-padding a bit list on the right preserves `ofBits`. -/
private theorem ofBits_append_replicate_false (l : List Bool) (k : ℕ) :
    ofBits (l ++ List.replicate k false) = ofBits l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, ofBits, List.foldr_cons] at ih ⊢
      rw [ih]; rfl
  | cons b l ih =>
    simp only [List.cons_append, ofBits, List.foldr_cons] at ih ⊢
    rw [ih]

/-- When `a.bits.length ≤ L`, `List.ofFn (toBitString L a)` equals `a.bits` padded with `false`. -/
private theorem ofFn_toBitString_eq {L a : ℕ} (ha : a.bits.length ≤ L) :
    List.ofFn (toBitString L a) = a.bits ++ List.replicate (L - a.bits.length) false := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  simp only [List.getElem_ofFn, toBitString, List.getElem_append, List.getD_eq_getElem?_getD]
  by_cases hlt : j < a.bits.length
  · simp [hlt]
  · simp [hlt]

/-- Reading back `toBitString L a` via `ofBits` recovers `a` whenever `a.bits.length ≤ L`. -/
theorem ofBits_ofFn_toBitString {L a : ℕ} (ha : a.bits.length ≤ L) :
    ofBits (List.ofFn (toBitString L a)) = a := by
  rw [ofFn_toBitString_eq ha, ofBits_append_replicate_false]
  exact Nat.foldr_bit_bits a

/-- The list inner product of an `L`-bit query with `a.bits` equals `toBitString L a ⬝ᵥ query`. -/
theorem listDot_ofFn_bits {L : ℕ} (a : ℕ) (query : BitString L) :
    listDot (List.ofFn query) a.bits = toBitString L a ⬝ᵥ query := by
  rw [listDot_eq_sum_getD, dotProduct]
  refine Finset.sum_equiv (finCongr (List.length_ofFn (f := query))) (by simp) fun i _ => ?_
  have hi : i.val < L := by simpa [List.length_ofFn] using i.isLt
  simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    toBitString, hi, ↓reduceDIte, Option.getD_some]
  exact mul_comm _ _

/-! ### Uniformity of quadratic residues under squaring -/

/-- Uniform distribution on the quadratic residues in `(ZMod d.modulus)ˣ`. -/
@[expose] noncomputable def uniformQR (d : BlumDesc) : PMF (ZMod d.modulus)ˣ :=
  letI : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
  PMF.uniformOfFinset (quadResidueSet d.p d.q) (by
    refine ⟨1, ?_⟩
    rw [mem_quadResidueSet_iff, Subgroup.mem_square]
    exact ⟨1, (mul_one 1).symm⟩)

/-- Squaring sends a uniform unit modulo `p * q` to a uniform quadratic residue. -/
theorem uniform_units_map_sq (d : BlumDesc) [NeZero (d.p * d.q)] :
    (PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).map (fun u => u ^ 2) = uniformQR d := by
  classical
  unfold uniformQR
  let sqHom : (ZMod (d.p * d.q))ˣ →* Subgroup.square (ZMod (d.p * d.q))ˣ :=
    { toFun := fun u => ⟨u ^ 2, ⟨u, sq u⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_pow] }
  have hsurj : Function.Surjective sqHom := by
    rintro ⟨x, u, rfl⟩
    exact ⟨u, by ext; simp [sqHom, sq]⟩
  let e : Subgroup.square (ZMod (d.p * d.q))ˣ ≃ quadResidueSet d.p d.q :=
    Equiv.subtypeEquivRight fun x => (mem_quadResidueSet_iff d.p d.q x).symm
  have hcomp : (fun u : (ZMod (d.p * d.q))ˣ => u ^ 2) = Subtype.val ∘ e ∘ sqHom := rfl
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp,
    Probability.PMF.uniformOfFintype_map_monoidHom sqHom hsurj,
    Probability.PMF.uniformOfFintype_map_equiv e]
  convert Probability.PMF.uniformOfFintype_finset_map_val (quadResidueSet d.p d.q)

/-- Squaring preserves the uniform distribution on quadratic residues modulo a Blum integer. -/
theorem uniformQR_map_sq (d : BlumDesc) :
    (uniformQR d).map (fun s => s ^ 2) = uniformQR d := by
  have : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
  have hblum : IsBlumModulus d.p d.q := ⟨⟨d.hp, d.hp3⟩, ⟨d.hq, d.hq3⟩, d.hpq⟩
  have hbij := sq_bijOn_quadResidueSet d.p d.q hblum
  let sqEquiv : quadResidueSet d.p d.q ≃ quadResidueSet d.p d.q :=
    Equiv.ofBijective (fun s => ⟨s.val ^ 2, hbij.mapsTo s.property⟩)
      ⟨fun a b hab => Subtype.ext (hbij.injOn a.property b.property (congrArg Subtype.val hab)),
       fun ⟨y, hy⟩ => by
         obtain ⟨x, hx, hxy⟩ := hbij.surjOn hy
         exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have : Nonempty ↥(quadResidueSet d.p d.q) := ⟨⟨1, by
    rw [mem_quadResidueSet_iff, Subgroup.mem_square]
    exact ⟨1, (mul_one 1).symm⟩⟩⟩
  have hval : (PMF.uniformOfFintype (quadResidueSet d.p d.q)).map Subtype.val = uniformQR d := by
    unfold uniformQR
    exact Probability.PMF.uniformOfFintype_finset_map_val (quadResidueSet d.p d.q)
  rw [← hval, PMF.map_comp]
  have hcomp : (fun s : (ZMod (d.p * d.q))ˣ => s ^ 2) ∘ Subtype.val = Subtype.val ∘ sqEquiv := rfl
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv sqEquiv]

/-- For a Blum modulus with `n`-bit primes, `N / 2 ^ (2 * N.bits.length) ≤ 1 / 2 ^ n`. -/
private theorem modulus_div_two_pow_two_mul_bits_le (d : BlumDesc) {n : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) :
    (d.modulus : ℝ≥0) / 2 ^ (2 * d.modulus.bits.length) ≤ 1 / 2 ^ n := by
  have hNlt : d.modulus < 2 ^ d.modulus.bits.length :=
    Nat.size_eq_bits_len d.modulus ▸ Nat.lt_size_self d.modulus
  have h2n : 2 ^ n ≤ 2 ^ d.modulus.bits.length := by
    cases n with
    | zero => exact Nat.one_le_pow _ _ (by omega)
    | succ m =>
      have hp : 2 ^ m ≤ d.p := Nat.lt_size.mp (by omega)
      have hNge : 2 ^ (m + 1) ≤ d.modulus := by
        rw [pow_succ]
        exact Nat.mul_le_mul hp d.hq.two_le
      exact le_trans hNge hNlt.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, two_mul, pow_add]
  exact_mod_cast Nat.mul_le_mul hNlt.le h2n

/-- Replacing the dyadic Rabin challenge `r ← sampleList (2 * |N|); y = rabinEval N (ofBits r)`
by squaring a uniform quadratic residue `s ← uniformQR d` changes advantage by at most
`5 / 2 ^ n`. -/
theorem advantage_rabinSample_qr_le (d : BlumDesc) {n : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (K : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (BitString.sampleList (2 * d.modulus.bits.length))).bind fun r =>
        K (rabinEval d.modulus (ofBits r)))
      ((uniformQR d).bind fun s =>
        K ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val) ≤
      5 / 2 ^ n := by
  have : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
  have hsample :
      (ProbComp.eval (BitString.sampleList (2 * d.modulus.bits.length))).bind (fun r =>
        K (rabinEval d.modulus (ofBits r))) =
      (ProbComp.eval (ProbComp.sampleModNat (2 * d.modulus.bits.length) d.modulus)).bind fun x =>
        K (rabinEval d.modulus x) := by
    rw [BitString.eval_sampleList, ProbComp.eval_sampleModNat, PMF.bind_map,
      BitString.uniformList, PMF.bind_map,
      ← Probability.PMF.uniformOfFintype_map_equiv (BitString.equivFin _).symm, PMF.bind_map]
    congr 1 with x : 1
    simp only [Function.comp_def, ofBits_ofFn, Equiv.apply_symm_apply, rabinEval]
    exact congrArg K (Nat.pow_mod x.val 2 d.modulus)
  have hqr :
      (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind (fun u =>
        K (rabinEval d.modulus (u : ZMod d.modulus).val)) =
      (uniformQR d).bind fun s =>
        K ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val := by
    have hsq : ((uniformQR d).bind fun s =>
          K ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val) =
        ((uniformQR d).map fun s : (ZMod d.modulus)ˣ => s ^ 2).bind fun s =>
          K (s : ZMod d.modulus).val :=
      (PMF.bind_map (uniformQR d) (fun s : (ZMod d.modulus)ˣ => s ^ 2)
        (fun s => K (s : ZMod d.modulus).val)).symm
    rw [hsq, uniformQR_map_sq d, ← uniform_units_map_sq d, PMF.bind_map]
    congr 1 with u : 1
    simp only [Function.comp_def, rabinEval, Units.val_pow_eq_pow_val, ← ZMod.val_natCast,
      Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [hsample, ← hqr]
  let f : ℕ → Game := fun x => K (rabinEval d.modulus x)
  have h1 := (Game.advantage_bind_sampleModNat_fin_le (2 * d.modulus.bits.length) d.modulus f).trans
    (modulus_div_two_pow_two_mul_bits_le d hsize)
  rw [Probability.PMF.uniformOfFintype_fin_bind (M := d.modulus) (f := f)] at h1
  have h2 := (Game.advantage_bind_units_le d.modulus fun x => f x.val).trans
    (sub_totient_div_lt d.hp d.hq d.hpq hsize.1 hsize.2).le
  calc _ ≤ _ := Game.advantage_triangle _
        ((PMF.uniformOfFintype (ZMod d.modulus)).bind fun x => f x.val) _
    _ ≤ 1 / 2 ^ n + 4 / 2 ^ n := add_le_add h1 h2
    _ = 5 / 2 ^ n := by ring

/-! ### Parity-prediction game and Goldreich–Levin Rabin inverter -/

/-- The Rabin parity-prediction game on uniform quadratic residues modulo Blum integers drawn from
`gen`: draw `d ← gen n`, uniform `s ← uniformQR d`, and uniform `|N|`-bit `mask`, and test whether
`P n ((N, s ^ 2), mask)` equals `listDot mask s.bits`. -/
@[expose] noncomputable def rabinParityGame (gen : BlumGen)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool) (n : ℕ) : Game :=
  (gen n).bind fun d =>
    (uniformQR d).bind fun s =>
      (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        (ProbComp.eval (P n ((d.modulus, ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val),
          mask))).map fun guess => guess == listDot mask (s : ZMod d.modulus).val.bits

/-- Coin tape length for a seeded Rabin parity predictor evaluated on `(n, ((N, y), query))` with
`query.length = (encNat N).length`. -/
@[expose] def rabinCoinBudget (c d n N y : ℕ) : ℕ :=
  c * (2 * n + 1 + (2 * (2 * (encNat N).length + 1 + (encNat y).length) + 1 +
    (encNat N).length) + 1) ^ d

/-- Exact encoded length of `(n, ((N, y), query))` under `encRabinPredictorInput` when
`query.length = (encNat N).length`. -/
private theorem length_encRabinPredictorInput (n N y : ℕ) (query : List Bool)
    (hq : query.length = (encNat N).length) :
    (encRabinPredictorInput (n, (N, y), query)).length + 1 =
      2 * n + 1 + (2 * (2 * (encNat N).length + 1 + (encNat y).length) + 1 +
        (encNat N).length) + 1 := by
  simp only [encRabinPredictorInput, length_encProd, encUnary_apply, encBits_apply,
    List.length_replicate, hq]

/-- Return the first candidate `cand` satisfying `powMod N (ofBits cand) 2 = y`, decoded via
`ofBits`, defaulting to `0`. -/
@[expose] def rabinCheckCandidates (N y : ℕ) (candidates : List (List Bool)) : ℕ :=
  ofBits ((candidates.find? (fun cand => powMod N (ofBits cand) 2 == y)).getD [])

/-- Uniform Goldreich–Levin Rabin inverter built from a deterministic seeded evaluator
`evaluate` of a parity predictor. -/
@[expose] noncomputable def rabinGLInverter
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree : ℕ)
    (n : ℕ) (Ny : ℕ × ℕ) : ProbComp ℕ := do
  let dim := (encNat Ny.1).length
  let k := maskCount dim (precision degree dim)
  let flip ← ProbComp.uniform Bool
  let coins ← BitString.sampleList (rabinCoinBudget c d n Ny.1 Ny.2)
  let masks ← BitString.sampleList (k * dim)
  let rows := listRows k dim masks
  let guesses := enumList k
  let cands := wordCandidates (fun query => evaluate (n, Ny, query) coins ^^ flip) dim rows guesses
  return rabinCheckCandidates Ny.1 Ny.2 cands

/-- `rabinCheckCandidates` is computable in polynomial time. -/
private theorem computableInPolyTime_rabinCheckCandidates {α : Type} {enc : α ↪ List Bool}
    {N y : α → ℕ} {cands : α → List (List Bool)}
    (hN : ComputableInPolyTime N enc encNat) (hy : ComputableInPolyTime y enc encNat)
    (hcands : ComputableInPolyTime cands enc (encList encBits)) :
    ComputableInPolyTime (fun a => rabinCheckCandidates (N a) (y a) (cands a)) enc encNat := by
  unfold rabinCheckCandidates
  have h1 := ComputableInPolyTime.fst enc encBits
  have h2 := ComputableInPolyTime.snd enc encBits
  have hpow := computableInPolyTime_powMod (hN.comp h1)
    (ComputableInPolyTime.bitsToNat.comp h2) (.const 2)
  have hpred : ComputableInPolyTime
      (fun p : α × List Bool => powMod (N p.1) (ofBits p.2) 2 == y p.1)
      (encProd enc encBits) encBool := by
    simpa only [Function.comp_def, ← beq_eq_decide] using
      ComputableInPolyTime.decide_eq' hpow (hy.comp h1)
  exact ComputableInPolyTime.bitsToNat.comp
    ((ComputableInPolyTime.findWithInput hcands hpred).optionGetDWithInput (.const []))

/-- `rabinCoinBudget` is computable in polynomial time in unary. -/
private theorem computableInPolyTime_rabinCoinBudget (c d : ℕ) :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => rabinCoinBudget c d x.1 x.2.1 x.2.2)
      encModulusChallengeInput encUnary := by
  have hn := ComputableInPolyTime.fst encUnary (encProd encNat encNat)
  have hNy := ComputableInPolyTime.snd encUnary (encProd encNat encNat)
  have hN := (ComputableInPolyTime.fst encNat encNat).comp hNy
  have hy := (ComputableInPolyTime.snd encNat encNat).comp hNy
  have hdim : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (encNat x.2.1).length)
      encModulusChallengeInput encUnary := (ComputableInPolyTime.encoding_length encNat).comp hN
  have hlenY : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (encNat x.2.2).length)
      encModulusChallengeInput encUnary := (ComputableInPolyTime.encoding_length encNat).comp hy
  have hinner :=
    ((ComputableInPolyTime.unary_mul' (.const 2) hdim).unary_add' (.const 1)).unary_add' hlenY
  have hmid :=
    ((ComputableInPolyTime.unary_mul' (.const 2) hinner).unary_add' (.const 1)).unary_add' hdim
  have hbase :=
    (((ComputableInPolyTime.unary_mul' (.const 2) hn).unary_add' (.const 1)).unary_add'
      hmid).unary_add' (.const 1)
  have hpow := (ComputableInPolyTime.unary_pow d).comp hbase
  exact ComputableInPolyTime.unary_mul' (.const c) hpow

/-- `rabinGLInverter` is uniform strict PPT whenever `evaluate` is polynomial-time. -/
theorem isPPTOn_rabinGLInverter
    {evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool}
    (hevaluate : ComputableInPolyTime (fun p : (ℕ × (ℕ × ℕ) × List Bool) × List Bool =>
      evaluate p.1 p.2) (encProd encRabinPredictorInput encBits) encBool)
    (c d degree : ℕ) :
    IsPPTOn encModulusChallengeInput encNat
      (fun input => rabinGLInverter evaluate c d degree input.1 input.2) := by
  let E0 := encModulusChallengeInput
  let E1 := encProd E0 encBool
  let E2 := encProd E1 encBits
  let E3 := encProd E2 encBits
  have hE0_n := ComputableInPolyTime.fst encUnary (encProd encNat encNat)
  have hE0_Ny := ComputableInPolyTime.snd encUnary (encProd encNat encNat)
  have hE0_N := (ComputableInPolyTime.fst encNat encNat).comp hE0_Ny
  have hE0_y := (ComputableInPolyTime.snd encNat encNat).comp hE0_Ny
  have hdim0 : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => (encNat x.2.1).length) E0 encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp hE0_N
  have hbudget0 := computableInPolyTime_rabinCoinBudget c d
  have hE1_0 := ComputableInPolyTime.fst E0 encBool
  have hE2_1 := ComputableInPolyTime.fst E1 encBits
  have hE2_0 := hE1_0.comp hE2_1
  have hE3_2 := ComputableInPolyTime.fst E2 encBits
  have hE3_0 := hE2_0.comp hE3_2
  have hdim3 := hdim0.comp hE3_0
  have hrows3 : ComputableInPolyTime
      (fun x : (((ℕ × ℕ × ℕ) × Bool) × List Bool) × List Bool =>
        listRows (maskCount (encNat x.1.1.1.2.1).length
          (precision degree (encNat x.1.1.1.2.1).length))
          (encNat x.1.1.1.2.1).length x.2) E3 (encList encBits) := by fun_prop
  have hguesses3 := polyTime_enumList_maskCount hdim3 degree
  have hpred3 : ComputableInPolyTime
      (fun p : ((((ℕ × ℕ × ℕ) × Bool) × List Bool) × List Bool) × List Bool =>
        evaluate (p.1.1.1.1.1, p.1.1.1.1.2, p.2) p.1.1.2 ^^ p.1.1.1.2)
      (encProd E3 encBits) encBool := by
    have hp1 := ComputableInPolyTime.fst E3 encBits
    have hq := ComputableInPolyTime.snd E3 encBits
    have h0 := hE3_0.comp hp1
    have hcoins := ((ComputableInPolyTime.snd E1 encBits).comp hE3_2).comp hp1
    have hflip := ((ComputableInPolyTime.snd E0 encBool).comp (hE2_1.comp hE3_2)).comp hp1
    have harg := ((hE0_n.comp h0).prod ((hE0_Ny.comp h0).prod hq)).prod hcoins
    exact ComputableInPolyTime.bool_xor.comp ((hevaluate.comp harg).prod hflip)
  have hcands3 := polyTime_wordCandidates (input := E3)
    (predictor := fun x query => evaluate (x.1.1.1.1, x.1.1.1.2, query) x.1.2 ^^ x.1.1.2)
    hpred3 hdim3 hrows3 hguesses3
  have hout3 := computableInPolyTime_rabinCheckCandidates (hE0_N.comp hE3_0) (hE0_y.comp hE3_0)
    hcands3
  have hmasksLen2 : ComputableInPolyTime
      (fun x : ((ℕ × ℕ × ℕ) × Bool) × List Bool =>
        maskCount (encNat x.1.1.2.1).length (precision degree (encNat x.1.1.2.1).length) *
          (encNat x.1.1.2.1).length) E2 encUnary := by fun_prop
  unfold rabinGLInverter
  exact (isPPTOn_uniform_bool E0).bind_with
    ((ComputableInPolyTime.sampleList (hbudget0.comp hE1_0)).bind_with
      ((ComputableInPolyTime.sampleList hmasksLen2).bind_with hout3.isPPTOn))

/-! ### Pointwise Goldreich–Levin decoding on quadratic residues -/

/-- Decoding `ofBits` on `checkCandidates` agrees with `rabinCheckCandidates` on `map List.ofFn`. -/
private theorem ofBits_ofFn_checkCandidates {dim : ℕ} (N y : ℕ) (clist : List (BitString dim)) :
    ofBits (List.ofFn (checkCandidates (fun bits : BitString dim =>
        powMod N (ofBits (List.ofFn bits)) 2) y clist)) =
      rabinCheckCandidates N y (clist.map List.ofFn) := by
  have hzero : ofBits (List.ofFn (0 : BitString dim)) = 0 := by
    have hrep : List.ofFn (0 : BitString dim) = List.replicate dim false := by
      change List.ofFn (fun _ : Fin dim => false) = _
      simp
    rw [hrep, ← List.nil_append (List.replicate dim false), ofBits_append_replicate_false]
    rfl
  simp only [checkCandidates, rabinCheckCandidates, List.find?_map, Function.comp_def]
  cases h : clist.find? (fun bits => powMod N (ofBits (List.ofFn bits)) 2 == y) with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    exact hzero
  | some c => simp

/-- For any Blum modulus with `n`-bit primes, `n ≤ N.bits.length`. -/
private theorem le_bits_length_of_size (d : BlumDesc) {n : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) : n ≤ d.modulus.bits.length := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hp : 2 ^ m ≤ d.p := Nat.lt_size.mp (by omega)
    have hNge : 2 ^ (m + 1) ≤ d.modulus := by rw [pow_succ]; exact Nat.mul_le_mul hp d.hq.two_le
    have hNlt : d.modulus < 2 ^ d.modulus.bits.length :=
      Nat.size_eq_bits_len d.modulus ▸ Nat.lt_size_self d.modulus
    exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hNge hNlt)).le

/-- Pointwise decoding bound for a fixed Blum modulus `d`, quadratic residue `s`, and deterministic
predictor `pred`. -/
private theorem agreement_le_half_add_two_mul_decode (d : BlumDesc) {n degree : ℕ}
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (s : (ZMod d.modulus)ˣ)
    (pred : List Bool → Bool) :
    let N := d.modulus
    let dim := N.bits.length
    let y := ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val
    let k := maskCount dim (precision degree dim)
    agreement (fun q : BitString dim => pred (List.ofFn q)) (toBitString dim (s : ZMod N).val) ≤
      1 / 2 + (1 / (precision degree n : ℝ)) / 2 +
        2 * (((BitString.uniformList (k * dim)).map fun masks =>
          decide (rabinEval N (rabinCheckCandidates N y
            (wordCandidates pred dim (listRows k dim masks) (enumList k))) = y)) true).toReal := by
  intro N dim y k
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  have hN0 : N ≠ 0 := d.modulus_pos.ne'
  have hprec_le : (precision degree n : ℝ) ≤ (precision degree dim : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_left
      (Nat.add_le_add_right (le_bits_length_of_size d hsize) 1) degree
  have heps_le : (1 / (precision degree dim : ℝ)) / 2 ≤ (1 / (precision degree n : ℝ)) / 2 := by
    have hp1 : (0 : ℝ) < (precision degree n : ℝ) := by exact_mod_cast precision_pos degree n
    have hp2 : (0 : ℝ) < (precision degree dim : ℝ) := by exact_mod_cast precision_pos degree dim
    gcongr
  have heps_nn : (0 : ℝ) ≤ (1 / (precision degree n : ℝ)) / 2 := by positivity
  have hslen : (s : ZMod N).val.bits.length ≤ dim := by
    dsimp only [dim]
    rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size (ZMod.val_lt (s : ZMod N)).le
  let x : BitString dim := toBitString dim (s : ZMod N).val
  let f : BitString dim → ℕ := fun bits => powMod N (ofBits (List.ofFn bits)) 2
  have hfx : f x = y := by
    simp only [f, x, ofBits_ofFn_toBitString hslen, powMod_of_ne_zero hN0, y,
      Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow]
    rw [ZMod.natCast_zmod_val]
  change agreement (fun q : BitString dim => pred (List.ofFn q)) x ≤ _
  by_cases hg : 1 / 2 + (1 / (precision degree dim : ℝ)) / 2 ≤
      agreement (fun q : BitString dim => pred (List.ofFn q)) x
  · have hhalf := invertFixed_success_ge_half f (fun q => pred (List.ofFn q)) x
      ((1 / (precision degree dim : ℝ)) / 2)
      (by have := precision_pos degree dim; positivity) (maskCount_pos _ _) hg
      (maskCount_sufficient dim _ (precision_pos degree dim))
    have hlaw : ((invertFixed f (fun q => pred (List.ofFn q)) k (f x)).map
          (fun z => f z == f x)) =
        (BitString.uniformList (k * dim)).map fun masks =>
          decide (rabinEval N (rabinCheckCandidates N y
            (wordCandidates pred dim (listRows k dim masks) (enumList k))) = y) := by
      rw [hfx, invertFixed, ← uniformList_blocks, PMF.map_comp, PMF.map_comp]
      congr 1 with masks : 1
      simp only [Function.comp_def, listRows_eq_ofFn, wordCandidates_eq_map,
        ← ofBits_ofFn_checkCandidates, f, rabinEval, powMod_of_ne_zero hN0, beq_eq_decide]
    rw [hlaw] at hhalf
    linarith [agreement_le_one (fun q : BitString dim => pred (List.ofFn q)) x]
  · linarith [ENNReal.toReal_nonneg (a := ((BitString.uniformList (k * dim)).map fun masks =>
      decide (rabinEval N (rabinCheckCandidates N y
        (wordCandidates pred dim (listRows k dim masks) (enumList k))) = y)) true)]

/-! ### Averaging over arbitrary-type PMFs -/

/-- `tsum` expansion of `((μ.bind f) b).toReal` without requiring `[Fintype α]`. -/
private theorem bind_apply_toReal_tsum {α β : Type*} (μ : PMF α) (f : α → PMF β) (b : β) :
    ((μ.bind f) b).toReal = ∑' a, (μ a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a =>
    ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (f a) b)]
  refine tsum_congr fun a => ENNReal.toReal_mul

/-- Pointwise affine bounds on `[0, 1]`-valued scores survive `tsum`-averaging over any PMF. -/
private theorem tsum_le_affine_of_support {α : Type*} (μ : PMF α) {a b : ℝ}
    {score bound : α → ℝ}
    (hs0 : ∀ x, 0 ≤ score x) (hs1 : ∀ x, score x ≤ 1)
    (hb0 : ∀ x, 0 ≤ bound x) (hb1 : ∀ x, bound x ≤ 1)
    (h : ∀ x ∈ μ.support, score x ≤ a + b * bound x) :
    (∑' x, (μ x).toReal * score x) ≤ a + b * ∑' x, (μ x).toReal * bound x := by
  have hm : Summable fun x => (μ x).toReal := Probability.PMF.summable_toReal μ
  have hsum_s : Summable fun x => (μ x).toReal * score x :=
    hm.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hs0 x))
      fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hs1 x)
  have hsum_b : Summable fun x => (μ x).toReal * bound x :=
    hm.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hb0 x))
      fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hb1 x)
  have hsum_rhs : Summable fun x => (μ x).toReal * a + b * ((μ x).toReal * bound x) :=
    (hm.mul_right a).add (hsum_b.mul_left b)
  calc (∑' x, (μ x).toReal * score x)
      ≤ ∑' x, ((μ x).toReal * a + b * ((μ x).toReal * bound x)) := by
        refine hsum_s.tsum_le_tsum (fun x => ?_) hsum_rhs
        by_cases hx : x ∈ μ.support
        · have hle := mul_le_mul_of_nonneg_left (h x hx) (ENNReal.toReal_nonneg (a := μ x))
          linarith
        · have hzero : (μ x).toReal = 0 := by
            rw [PMF.mem_support_iff, not_not] at hx
            simp [hx]
          simp [hzero]
    _ = (∑' x, (μ x).toReal * a) + ∑' x, b * ((μ x).toReal * bound x) :=
        (hm.mul_right a).tsum_add (hsum_b.mul_left b)
    _ = a + b * ∑' x, (μ x).toReal * bound x := by
        rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul, tsum_mul_left]

/-- The QR-world Rabin inversion game for a fixed sign bit `flip`. -/
private noncomputable def qrInvertFlip (gen : BlumGen)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree : ℕ)
    (flip : Bool) (n : ℕ) : Game :=
  (gen n).bind fun desc =>
    (uniformQR desc).bind fun s =>
      let N := desc.modulus
      let dim := N.bits.length
      let y := ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val
      let k := maskCount dim (precision degree dim)
      (BitString.uniformList (rabinCoinBudget c d n N y)).bind fun coins =>
        (BitString.uniformList (k * dim)).map fun masks =>
          decide (rabinEval N (rabinCheckCandidates N y
            (wordCandidates (fun query => evaluate (n, (N, y), query) coins ^^ flip)
              dim (listRows k dim masks) (enumList k))) = y)

/-- Expressing `rabinParityGame` with a fixed sign `flip` through the seeded evaluator. -/
private theorem eval_rabinParityGame_flip (gen : BlumGen)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ inp, ProbComp.eval (P inp.1 inp.2) =
      (BitString.uniformList (c * ((encRabinPredictorInput inp).length + 1) ^ d)).map
        (evaluate inp))
    (flip : Bool) (n : ℕ) :
    ((rabinParityGame gen P n).map (fun b => b ^^ flip) true).toReal =
      ∑' desc : BlumDesc, (gen n desc).toReal *
        ∑' s : (ZMod desc.modulus)ˣ, (uniformQR desc s).toReal *
          ∑' coins : List Bool,
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val) coins).toReal *
            agreement (fun q : BitString desc.modulus.bits.length =>
              evaluate (n, (desc.modulus,
                ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                List.ofFn q) coins ^^ flip)
              (toBitString desc.modulus.bits.length (s : ZMod desc.modulus).val) := by
  have hinner : ∀ (desc : BlumDesc) (s : (ZMod desc.modulus)ˣ),
      let N := desc.modulus
      let dim := N.bits.length
      let y := ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val
      (((BitString.uniformList dim).bind fun mask =>
          (ProbComp.eval (P n ((N, y), mask))).map fun guess =>
            (guess == listDot mask (s : ZMod N).val.bits) ^^ flip) true).toReal =
        ∑' coins : List Bool,
          (BitString.uniformList (rabinCoinBudget c d n N y) coins).toReal *
            agreement (fun q : BitString dim => evaluate (n, (N, y), List.ofFn q) coins ^^ flip)
              (toBitString dim (s : ZMod N).val) := by
    intro desc s N dim y
    have hstep :
        ((BitString.uniformList dim).bind fun mask =>
          (ProbComp.eval (P n ((N, y), mask))).map fun guess =>
            (guess == listDot mask (s : ZMod N).val.bits) ^^ flip) =
        (BitString.uniformList (rabinCoinBudget c d n N y)).bind fun coins =>
          (PMF.uniformOfFintype (BitString dim)).map fun q =>
            (evaluate (n, (N, y), List.ofFn q) coins ^^ flip) ==
              toBitString dim (s : ZMod N).val ⬝ᵥ q := by
      rw [BitString.uniformList, PMF.bind_map]
      have hbody : (fun q : BitString dim =>
          (ProbComp.eval (P n ((N, y), List.ofFn q))).map fun guess =>
            (guess == listDot (List.ofFn q) (s : ZMod N).val.bits) ^^ flip) =
          (fun q : BitString dim =>
            (BitString.uniformList (rabinCoinBudget c d n N y)).bind fun coins =>
              PMF.pure ((evaluate (n, (N, y), List.ofFn q) coins ^^ flip) ==
                toBitString dim (s : ZMod N).val ⬝ᵥ q)) := funext fun q => by
        rw [hrealize (n, (N, y), List.ofFn q),
          length_encRabinPredictorInput n N y (List.ofFn q) (by simp [dim, encNat_apply]),
          PMF.map_comp]
        simp only [PMF.map, Function.comp_def, listDot_ofFn_bits, rabinCoinBudget]
        congr 1 with coins : 1
        cases evaluate (n, (N, y), List.ofFn q) coins <;>
          cases toBitString dim (s : ZMod N).val ⬝ᵥ q <;> cases flip <;> rfl
      change (PMF.uniformOfFintype (BitString dim)).bind (fun q =>
          (ProbComp.eval (P n ((N, y), List.ofFn q))).map fun guess =>
            (guess == listDot (List.ofFn q) (s : ZMod N).val.bits) ^^ flip) = _
      rw [hbody, PMF.bind_comm]
      rfl
    rw [hstep, bind_apply_toReal_tsum]
    refine tsum_congr fun coins => ?_
    rw [agreement_eq_probability]
  unfold rabinParityGame
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [bind_apply_toReal_tsum]
  refine tsum_congr fun desc => ?_
  rw [bind_apply_toReal_tsum]
  congr 1
  refine tsum_congr fun s => ?_
  congr 1
  exact hinner desc s

/-- Iterated `tsum` expansion of `qrInvertFlip`. -/
private theorem eval_qrInvertFlip_tsum (gen : BlumGen)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree : ℕ)
    (flip : Bool) (n : ℕ) :
    (qrInvertFlip gen evaluate c d degree flip n true).toReal =
      ∑' desc : BlumDesc, (gen n desc).toReal *
        ∑' s : (ZMod desc.modulus)ˣ, (uniformQR desc s).toReal *
          ∑' coins : List Bool,
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val) coins).toReal *
            (((BitString.uniformList (maskCount desc.modulus.bits.length
                (precision degree desc.modulus.bits.length) * desc.modulus.bits.length)).map
              fun masks => decide (rabinEval desc.modulus
                (rabinCheckCandidates desc.modulus
                  ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
                  (wordCandidates (fun query => evaluate (n, (desc.modulus,
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                    query) coins ^^ flip) desc.modulus.bits.length
                    (listRows (maskCount desc.modulus.bits.length
                      (precision degree desc.modulus.bits.length)) desc.modulus.bits.length masks)
                    (enumList (maskCount desc.modulus.bits.length
                      (precision degree desc.modulus.bits.length))))) =
                ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)) true).toReal := by
  unfold qrInvertFlip
  rw [bind_apply_toReal_tsum]
  refine tsum_congr fun desc => ?_
  rw [bind_apply_toReal_tsum]
  congr 1
  refine tsum_congr fun s => ?_
  rw [bind_apply_toReal_tsum]

/-- One-sided Goldreich–Levin bound for a fixed sign bit `flip`. -/
private theorem rabinParityGame_flip_le {gen : BlumGen}
    (hsize : ∀ n, ∀ d ∈ (gen n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ inp, ProbComp.eval (P inp.1 inp.2) =
      (BitString.uniformList (c * ((encRabinPredictorInput inp).length + 1) ^ d)).map
        (evaluate inp))
    (degree : ℕ) (flip : Bool) (n : ℕ) :
    ((rabinParityGame gen P n).map (fun b => b ^^ flip) true).toReal ≤
      1 / 2 + (1 / (precision degree n : ℝ)) / 2 +
        2 * (qrInvertFlip gen evaluate c d degree flip n true).toReal := by
  rw [eval_rabinParityGame_flip gen P evaluate c d hrealize flip n,
    eval_qrInvertFlip_tsum gen evaluate c d degree flip n]
  have hagr0 : ∀ (L : ℕ) (p : BitString L → Bool) (x : BitString L), 0 ≤ agreement p x :=
    fun _ p x => by rw [agreement_eq_probability]; exact ENNReal.toReal_nonneg
  have hsum_le_one : ∀ {α : Type} (μ : PMF α) {g : α → ℝ},
      (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → ∑' x, (μ x).toReal * g x ≤ 1 := by
    intro α μ g hg0 hg1
    have h := tsum_le_affine_of_support μ (a := 1) (b := 0) (score := g) (bound := fun _ => 0)
      hg0 hg1 (fun _ => le_rfl) (fun _ => by norm_num) (fun x _ => by linarith [hg1 x])
    simpa using h
  have hsum_nonneg : ∀ {α : Type} (μ : PMF α) {g : α → ℝ},
      (∀ x, 0 ≤ g x) → 0 ≤ ∑' x, (μ x).toReal * g x :=
    fun μ _ hg0 => tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hg0 x)
  refine tsum_le_affine_of_support (gen n)
    (fun desc => hsum_nonneg (uniformQR desc) fun s => hsum_nonneg _ fun coins => hagr0 _ _ _)
    (fun desc => hsum_le_one (uniformQR desc)
      (fun s => hsum_nonneg _ fun coins => hagr0 _ _ _)
      fun s => hsum_le_one _ (fun coins => hagr0 _ _ _) fun coins => agreement_le_one _ _)
    (fun desc => hsum_nonneg (uniformQR desc) fun s => hsum_nonneg _ fun coins =>
      ENNReal.toReal_nonneg)
    (fun desc => hsum_le_one (uniformQR desc)
      (fun s => hsum_nonneg _ fun coins => ENNReal.toReal_nonneg)
      fun s => hsum_le_one _ (fun coins => ENNReal.toReal_nonneg)
        fun coins => Probability.PMF.toReal_apply_le_one _ _)
    fun desc hdesc => ?_
  refine tsum_le_affine_of_support (uniformQR desc)
    (fun s => hsum_nonneg _ fun coins => hagr0 _ _ _)
    (fun s => hsum_le_one _ (fun coins => hagr0 _ _ _) fun coins => agreement_le_one _ _)
    (fun s => hsum_nonneg _ fun coins => ENNReal.toReal_nonneg)
    (fun s => hsum_le_one _ (fun coins => ENNReal.toReal_nonneg)
      fun coins => Probability.PMF.toReal_apply_le_one _ _)
    fun s _ => ?_
  refine tsum_le_affine_of_support _
    (fun coins => hagr0 _ _ _) (fun coins => agreement_le_one _ _)
    (fun coins => ENNReal.toReal_nonneg) (fun coins => Probability.PMF.toReal_apply_le_one _ _)
    fun coins _ => ?_
  exact agreement_le_half_add_two_mul_decode desc (hsize n desc hdesc) s
    (fun query => evaluate (n, (desc.modulus,
      ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val), query) coins ^^ flip)

/-- The QR-world inversion game for `rabinGLInverter` averages the two sign-bit games `flip`. -/
private theorem qrSigned_eq_flip_mix (gen : BlumGen)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d degree n : ℕ) :
    let inv := rabinGLInverter evaluate c d degree
    let qrSigned : Game := (gen n).bind fun desc =>
      (uniformQR desc).bind fun s =>
        (ProbComp.eval (inv n (desc.modulus,
          ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val))).map fun x' =>
            decide (rabinEval desc.modulus x' =
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)
    (qrSigned true).toReal =
      (1 / 2) * (qrInvertFlip gen evaluate c d degree false n true).toReal +
        (1 / 2) * (qrInvertFlip gen evaluate c d degree true n true).toReal := by
  intro inv qrSigned
  have hstep : qrSigned = (PMF.uniformOfFintype Bool).bind fun flip =>
      qrInvertFlip gen evaluate c d degree flip n := by
    simp only [qrSigned, qrInvertFlip, inv, rabinGLInverter, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, BitString.eval_sampleList, PMF.map_bind,
      PMF.pure_map, encNat_apply]
    have hinner : ∀ desc : BlumDesc,
        ((uniformQR desc).bind fun s =>
          (PMF.uniformOfFintype Bool).bind fun flip =>
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)).bind fun coins =>
              (BitString.uniformList (maskCount desc.modulus.bits.length
                (precision degree desc.modulus.bits.length) * desc.modulus.bits.length)).bind
                fun masks =>
                  PMF.pure (decide (rabinEval desc.modulus (rabinCheckCandidates desc.modulus
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
                    (wordCandidates (fun query => evaluate (n, (desc.modulus,
                      ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                      query) coins ^^ flip) desc.modulus.bits.length
                      (listRows (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length)) desc.modulus.bits.length masks)
                      (enumList (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length))))) =
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val))) =
        (PMF.uniformOfFintype Bool).bind fun flip =>
          (uniformQR desc).bind fun s =>
            (BitString.uniformList (rabinCoinBudget c d n desc.modulus
              ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)).bind fun coins =>
              (BitString.uniformList (maskCount desc.modulus.bits.length
                (precision degree desc.modulus.bits.length) * desc.modulus.bits.length)).map
                fun masks =>
                  decide (rabinEval desc.modulus (rabinCheckCandidates desc.modulus
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val
                    (wordCandidates (fun query => evaluate (n, (desc.modulus,
                      ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val),
                      query) coins ^^ flip) desc.modulus.bits.length
                      (listRows (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length)) desc.modulus.bits.length masks)
                      (enumList (maskCount desc.modulus.bits.length
                        (precision degree desc.modulus.bits.length))))) =
                    ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val) := fun desc => by
      rw [PMF.bind_comm (uniformQR desc)]
      rfl
    simp_rw [hinner]
    rw [PMF.bind_comm (gen n)]
  rw [hstep, Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply, one_div, add_comm]

/-- Combining both sign bits bounds the guessing advantage of `rabinParityGame` by
`1 / precision + 4 * (succProbability (rabinInversionGame ...) + 5 / 2 ^ n)`. -/
private theorem guessingAdvantage_rabinParityGame_le {gen : BlumGen}
    (hsize : ∀ n, ∀ d ∈ (gen n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool)
    (evaluate : (ℕ × (ℕ × ℕ) × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ inp, ProbComp.eval (P inp.1 inp.2) =
      (BitString.uniformList (c * ((encRabinPredictorInput inp).length + 1) ^ d)).map
        (evaluate inp))
    (degree n : ℕ) :
    Game.guessingAdvantage (rabinParityGame gen P n) ≤
      (1 : ℝ≥0) / (precision degree n : ℝ≥0) +
        4 * (Game.succProbability
          (rabinInversionGame gen (rabinGLInverter evaluate c d degree) n) + 5 / 2 ^ n) := by
  let inv := rabinGLInverter evaluate c d degree
  let qrSigned : Game := (gen n).bind fun desc =>
    (uniformQR desc).bind fun s =>
      (ProbComp.eval (inv n (desc.modulus,
        ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val))).map fun x' =>
          decide (rabinEval desc.modulus x' =
            ((s ^ 2 : (ZMod desc.modulus)ˣ) : ZMod desc.modulus).val)
  have hsplit := qrSigned_eq_flip_mix gen evaluate c d degree n
  have hadv : Game.advantage (rabinInversionGame gen inv n) qrSigned ≤ 5 / 2 ^ n := by
    unfold rabinInversionGame qrSigned
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine Game.advantage_bind_le_of_support _ _ _ fun desc hdesc => ?_
    exact advantage_rabinSample_qr_le desc (hsize n desc hdesc) fun y =>
      (ProbComp.eval (inv n (desc.modulus, y))).bind fun x' =>
        PMF.pure (decide (rabinEval desc.modulus x' = y))
  have hadv_r : |(rabinInversionGame gen inv n true).toReal - (qrSigned true).toReal| ≤
      5 / 2 ^ n := by
    have hcoe : (Game.advantage (rabinInversionGame gen inv n) qrSigned : ℝ) ≤ 5 / 2 ^ n := by
      exact_mod_cast hadv
    simpa only [Game.coe_advantage, Game.succProbability, ENNReal.coe_toNNReal_eq_toReal] using hcoe
  have hclose_r : (qrSigned true).toReal ≤
      (rabinInversionGame gen (rabinGLInverter evaluate c d degree) n true).toReal + 5 / 2 ^ n := by
    dsimp only [inv] at hadv_r
    linarith [(abs_le.mp hadv_r).1]
  have hf := rabinParityGame_flip_le hsize P evaluate c d hrealize degree false n
  have ht := rabinParityGame_flip_le hsize P evaluate c d hrealize degree true n
  have hm_false : (rabinParityGame gen P n).map (fun b => b ^^ false) =
      rabinParityGame gen P n := by
    have hid : (fun b : Bool => b ^^ false) = id := funext fun b => by cases b <;> rfl
    rw [hid, PMF.map_id]
  have hm_true : ((rabinParityGame gen P n).map (fun b => b ^^ true) true).toReal =
      1 - (rabinParityGame gen P n true).toReal := by
    have hnot : (fun b : Bool => b ^^ true) = Bool.not := funext fun b => by cases b <;> rfl
    rw [hnot]
    change (Game.succProbability ((rabinParityGame gen P n).map Bool.not) : ℝ) = _
    rw [Game.succProbability_not, Game.failProbability_eq,
      NNReal.coe_sub (Game.succProbability_le_one _)]
    rfl
  rw [hm_false] at hf
  rw [hm_true] at ht
  have hnn_f : 0 ≤ (qrInvertFlip gen evaluate c d degree false n true).toReal :=
    ENNReal.toReal_nonneg
  have hnn_t : 0 ≤ (qrInvertFlip gen evaluate c d degree true n true).toReal :=
    ENNReal.toReal_nonneg
  have heps_nn : (0 : ℝ) ≤ 1 / (precision degree n : ℝ) := by positivity
  rw [← NNReal.coe_le_coe, Game.coe_guessingAdvantage]
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-- **Goldreich–Levin hard-core bit for Rabin squaring on Blum moduli**: under `RabinOneWay gen`
(for generators whose prime factors have at least `n` bits), no uniform strict-PPT predictor can
predict `listDot mask s.bits` from `(N, s ^ 2 mod N, mask)` with nonnegligible bias. -/
theorem RabinOneWay.negligible_rabinParityGame {gen : BlumGen}
    (hsize : ∀ n, ∀ d ∈ (gen n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hRabin : RabinOneWay gen)
    {P : ℕ → (ℕ × ℕ) × List Bool → ProbComp Bool}
    (hP : IsPPTOn encRabinPredictorInput encBool (fun input => P input.1 input.2)) :
    Negligible fun n => Game.guessingAdvantage (rabinParityGame gen P n) := by
  obtain ⟨c, d, evaluate, heval, hrealize⟩ := hP.exists_seeded_evaluator
  rw [negligible_iff_coe]
  intro k
  let inv := rabinGLInverter evaluate c d (k + 1)
  have hInv : Negligible fun n =>
      4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) :=
    ((hRabin _ (isPPTOn_rabinGLInverter heval c d (k + 1))).add
      (negligible_const_div_two_pow 5)).const_mul 4
  have htail : Filter.Tendsto (fun n : ℕ =>
      (n : ℝ) ^ k * (1 / (precision (k + 1) n : ℝ))) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) ^ k ≤ ((n : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k
    have hprec : (precision (k + 1) n : ℝ) = ((n : ℝ) + 1) ^ (k + 1) := by
      simp [precision]
    rw [hprec, pow_succ]
    calc (n : ℝ) ^ k * (1 / (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1)))
        ≤ ((n : ℝ) + 1) ^ k * (1 / (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1))) := by gcongr
      _ = 1 / ((n : ℝ) + 1) := by field_simp
  have hsum := htail.add (negligible_iff_coe.mp hInv k)
  rw [add_zero] at hsum
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hsum
  have hbound : (Game.guessingAdvantage (rabinParityGame gen P n) : ℝ) ≤
      1 / (precision (k + 1) n : ℝ) +
        (4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) : ℝ) := by
    exact_mod_cast guessingAdvantage_rabinParityGame_le hsize P evaluate c d hrealize (k + 1) n
  calc (n : ℝ) ^ k * (Game.guessingAdvantage (rabinParityGame gen P n) : ℝ)
      ≤ (n : ℝ) ^ k * (1 / (precision (k + 1) n : ℝ) +
          (4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (n : ℝ) ^ k * (1 / (precision (k + 1) n : ℝ)) +
          (n : ℝ) ^ k *
            (4 * (Game.succProbability (rabinInversionGame gen inv n) + 5 / 2 ^ n) : ℝ) := by
        ring

end Cslib.Crypto.BlumGoldwasser
