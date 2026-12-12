/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
public import CslibFrontier.Crypto.Protocols.Ligero.IOP
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Composed `(μ + 3)`-Round Sumcheck + Full Ligero `PublicCoinIOP` and Completeness

Constructs the composed `(μ + 3)`-round `PublicCoinIOP` (`composedSumcheckLigeroIOP`) combining a
commit-first Ligero witness tableau with a `μ`-round Sumcheck reduction:
* **Round `0`**: Prover commits the Ligero column oracle `π₀` (fixing the UDR-extracted witness
  `V = ligeroExtractFromTable α k hnd e π₀` *before* Sumcheck begins).
* **Rounds `1 .. μ`**: Prover sends degree-`≤ dSc` Sumcheck univariate polynomials `g_i` and
  verifier samples uniform field challenges `ρ_i : F`.
* **Round `μ + 1`**: Verifier samples `rRep` Ligero affine batching triples `(cLdt, cDot, cQuad)`
  for the derived full Ligero instance `x.derivedLigero ρ claim_μ`.
* **Round `μ + 2`**: Prover sends `(pLdt, pDot, pQuad)` and verifier samples `t` shared extension
  column queries strictly inside `Fin n ↪ Fin (2 ^ d)` (rejecting Merkle padding leaves).

Also constructs concrete bit-list symbol codecs (`fintypeEncSym` / `fintypeDecSym`) with proved
`LeftInverse` and exact bit length, proves blinded completeness over arbitrary valid masks (and
`IOPCompleteness` with `zeroBlinding`), and discharges `bcsVerifyROM` Merkle query cost directly to
`q_V = (μ + 1 + t) * (d + 1)`.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.polyOfCoeffs`, `coeffsOfPoly`: finite `Fin (dSc + 1) → F`
  representation of degree-`≤ dSc` univariate Sumcheck round polynomials.
* `Cslib.Crypto.Protocols.Ligero.fintypeEncSym`, `fintypeDecSym`: concrete bit-list encoding and
  decoding for any finite symbol alphabet.
* `Cslib.Crypto.Protocols.Ligero.ComposedStmt`, `composedRel`: composed Sumcheck + full Ligero
  statement and challenge-independent witness satisfaction relation.
* `Cslib.Crypto.Protocols.Ligero.ComposedOracleSym`, `ComposedChal`: finite oracle alphabet and
  challenge space (`Fintype`, `DecidableEq`, `Nonempty`).
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP`, `composedIopExtract`: composed
  `(μ + 3)`-round `PublicCoinIOP` and straight-line Round-0 extractor.
* `Cslib.Crypto.Protocols.Ligero.scTraceFold`, `scStepsOfTail`: deterministic Sumcheck trace
  folding helpers shared with round-by-round soundness.

## Main results

* `Cslib.Crypto.Protocols.Ligero.natDegree_polyOfCoeffs_le`, `polyOfCoeffs_coeffsOfPoly`:
  degree preservation and round-trip for finite polynomial coefficients.
* `Cslib.Crypto.Protocols.Ligero.length_fintypeEncSym`, `fintypeDecSym_leftInverse`: exact
  encoded bit length and `LeftInverse` for `fintypeEncSym`.
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_queries_no_padding`: Merkle padding-leaf
  rejection for all Round-0 queries.
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_verify_cost`: concrete verifier Merkle
  query bound `q_V = (μ + 1 + t) * (d + 1)` for proofs with `op.path.length ≤ d`.
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_complete_of_masks`,
  `composedSumcheckLigeroIOP_complete`: perfect blinded completeness and `IOPCompleteness`.

## References

* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic Methods for Interactive Proof
  Systems*][LundFortnowKarloffNisan1992], J. ACM, 1992 (locator not verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
  (locator not verified).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017, Sections 4.1–4.2
  (step toward #643).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Probability.PMF
open scoped ENNReal

/-! ### 1. Finite Coefficient Representation & Concrete Bit-List Codec -/

section CodecAndPoly

/-- Evaluate a coefficient vector `g : Fin (dSc + 1) → F` as a univariate polynomial of
`natDegree ≤ dSc`. -/
@[expose] noncomputable def polyOfCoeffs {F : Type} [Field F] {dSc : ℕ}
    (g : Fin (dSc + 1) → F) : Polynomial F :=
  ∑ j : Fin (dSc + 1), Polynomial.C (g j) * Polynomial.X ^ j.val

/-- Extract the coefficient vector `Fin (dSc + 1) → F` of a polynomial `p`. -/
@[expose] noncomputable def coeffsOfPoly {F : Type} [Field F] (dSc : ℕ)
    (p : Polynomial F) : Fin (dSc + 1) → F :=
  fun j => p.coeff j.val

/-- `polyOfCoeffs g` always has `natDegree ≤ dSc`. -/
theorem natDegree_polyOfCoeffs_le {F : Type} [Field F] {dSc : ℕ} (g : Fin (dSc + 1) → F) :
    (polyOfCoeffs g).natDegree ≤ dSc := by
  dsimp only [polyOfCoeffs]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have h1 : (Polynomial.C (g j) * Polynomial.X ^ j.val).natDegree ≤
      (Polynomial.C (g j)).natDegree + (Polynomial.X ^ j.val : Polynomial F).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (Polynomial.C (g j)).natDegree = 0 := Polynomial.natDegree_C (g j)
  have h3 : (Polynomial.X ^ j.val : Polynomial F).natDegree ≤ j.val :=
    Polynomial.natDegree_X_pow_le j.val
  omega

/-- Round-trip: `polyOfCoeffs (coeffsOfPoly dSc p) = p` whenever `p.natDegree ≤ dSc`. -/
theorem polyOfCoeffs_coeffsOfPoly {F : Type} [Field F] {dSc : ℕ} {p : Polynomial F}
    (hp : p.natDegree ≤ dSc) : polyOfCoeffs (coeffsOfPoly dSc p) = p := by
  ext k
  dsimp only [polyOfCoeffs, coeffsOfPoly]
  have hsum : (∑ j : Fin (dSc + 1), Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val).coeff k =
      ∑ j : Fin (dSc + 1), (Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val).coeff k := by
    simpa only [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff F k)
        (fun j : Fin (dSc + 1) => Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val) Finset.univ
  rw [hsum]
  by_cases hk : k < dSc + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro j _ hjk
      have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hzero : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : k ≠ j.val := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp only [hne, ↓reduceIte, mul_zero]

private def encodeNatBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, n => (n % 2 == 1) :: encodeNatBits w (n / 2)

private def decodeNatBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * decodeNatBits bs

private theorem length_encodeNatBits : ∀ (w n : ℕ), (encodeNatBits w n).length = w
  | 0, _ => rfl
  | w + 1, n => by simp only [encodeNatBits, List.length_cons, length_encodeNatBits w (n / 2)]

private theorem decodeNatBits_encodeNatBits : ∀ (w n : ℕ), n < 2 ^ w →
    decodeNatBits (encodeNatBits w n) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    dsimp only [encodeNatBits, decodeNatBits]
    omega
  | w + 1, n, hn => by
    have hlt : n / 2 < 2 ^ w := by
      have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ, Nat.mul_comm]
      omega
    have ih := decodeNatBits_encodeNatBits w (n / 2) hlt
    dsimp only [encodeNatBits, decodeNatBits]
    rw [ih]
    by_cases hmod : n % 2 = 1
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]
      omega
    · have h0 : n % 2 = 0 := by omega
      simp only [h0, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Concrete bit-list encoder for any `Fintype` symbol alphabet `Sym`. -/
noncomputable def fintypeEncSym {Sym : Type} [Fintype Sym] (s : Sym) : List Bool :=
  encodeNatBits (Fintype.card Sym) (Fintype.equivFin Sym s).val

/-- Concrete bit-list decoder for any `Fintype` symbol alphabet `Sym`. -/
noncomputable def fintypeDecSym {Sym : Type} [Fintype Sym]
    (defaultSym : Sym) (bs : List Bool) : Sym :=
  let n := decodeNatBits bs
  if h : n < Fintype.card Sym then (Fintype.equivFin Sym).symm ⟨n, h⟩ else defaultSym

/-- Exact bit length of `fintypeEncSym s`: always `Fintype.card Sym`. -/
theorem length_fintypeEncSym {Sym : Type} [Fintype Sym] (s : Sym) :
    (fintypeEncSym s).length = Fintype.card Sym :=
  length_encodeNatBits _ _

/-- Concrete `LeftInverse` proof for `fintypeEncSym` / `fintypeDecSym`. -/
theorem fintypeDecSym_leftInverse {Sym : Type} [Fintype Sym] (defaultSym : Sym) :
    Function.LeftInverse (fintypeDecSym defaultSym) (fintypeEncSym (Sym := Sym)) := by
  intro s
  dsimp only [fintypeDecSym, fintypeEncSym]
  have hlt_pow : (Fintype.equivFin Sym s).val < 2 ^ Fintype.card Sym :=
    lt_trans (Fintype.equivFin Sym s).isLt Nat.lt_two_pow_self
  rw [decodeNatBits_encodeNatBits (Fintype.card Sym) (Fintype.equivFin Sym s).val hlt_pow,
    dite_eq_left_of_eq_true (eq_true (Fintype.equivFin Sym s).isLt)]
  exact (Fintype.equivFin Sym).symm_apply_apply s

/-- `Fintype` instance for `LigeroColSym`. -/
instance instFintypeLigeroColSym {F : Type} [Fintype F] {m rRep : ℕ} :
    Fintype (LigeroColSym F m rRep) :=
  Fintype.ofEquiv (((Fin rRep → F) × (Fin rRep → F)) × ((Fin rRep → F) × (Fin m → F)))
    { toFun := fun | ((a, b), (c, d)) => ⟨a, b, c, d⟩
      invFun := fun s => ((s.uLdt, s.uDot), (s.uQuad, s.uWit))
      left_inv := fun | ((_, _), (_, _)) => rfl
      right_inv := fun _ => rfl }

/-- `Fintype` instance for `LigeroRespSym`. -/
instance instFintypeLigeroRespSym {F : Type} [Fintype F] {n rRep : ℕ} :
    Fintype (LigeroRespSym F n rRep) :=
  Fintype.ofEquiv (((Fin rRep → Fin n → F) × (Fin rRep → Fin n → F)) × (Fin rRep → Fin n → F))
    { toFun := fun | ((a, b), c) => ⟨a, b, c⟩
      invFun := fun s => ((s.pLdt, s.pDot), s.pQuad)
      left_inv := fun | ((_, _), _) => rfl
      right_inv := fun _ => rfl }

end CodecAndPoly

/-! ### 2. Composed `(μ + 3)`-Round Sumcheck + Full Ligero IOP -/

section ComposedDef

/-- Public statement for the composed `(μ + 3)`-round Sumcheck + full Ligero protocol:
a witness-dependent `μ`-variate Sumcheck polynomial `scPoly V` of individual degree `≤ dSc`,
claimed hypercube sum `claimedSum`, base witness constraint `baseRel`, and derived full Ligero
statement `derivedLigero ρ claim_μ` binding `eval ρ (scPoly V) = claim_μ` and `baseRel V`. -/
structure ComposedStmt (F : Type) [Field F] (μ dSc m nLin nQuad w n k : ℕ) (α : Fin n → F) where
  /-- Sumcheck polynomial determined by the RS-encoded witness matrix `V`. -/
  scPoly : (Fin m → Fin n → F) → MvPolynomial (Fin μ) F
  /-- Individual variable degree bound `≤ dSc` for any RS-encoded witness `V`. -/
  hScDeg : ∀ V, (∀ row, V row ∈ reedSolomon α k) → ∀ j : Fin μ, (scPoly V).degreeOf j ≤ dSc
  /-- Public claimed Boolean-hypercube sum `∑_{b ∈ {0,1}^μ} scPoly V b`. -/
  claimedSum : F
  /-- Challenge-independent circuit / witness constraint checked by the derived Ligero stage. -/
  baseRel : (Fin m → Fin n → F) → Prop
  /-- Derived full Ligero system induced by Sumcheck challenges `ρ` and claim `claim_μ`. -/
  derivedLigero : (Fin μ → F) → F → LigeroFullStmt F m nLin nQuad w n k α
  /-- Soundness binding: satisfying `derivedLigero ρ claim_μ` implies `baseRel V` AND binds the
  Sumcheck final evaluation `eval ρ (scPoly V) = claim_μ`. -/
  hBind : ∀ V ρ claim_μ, ligeroFullRel (derivedLigero ρ claim_μ) V →
    baseRel V ∧ MvPolynomial.eval ρ (scPoly V) = claim_μ
  /-- Completeness compatibility: any witness satisfying RS encoding, claimed sum, and `baseRel`
  satisfies `derivedLigero ρ (eval ρ (scPoly V))` for every Sumcheck challenge vector `ρ`. -/
  hComplete : ∀ V, (∀ row, V row ∈ reedSolomon α k) →
    Cslib.Interactive.Sumcheck.partialSum (scPoly V) Fin.elim0 = claimedSum → baseRel V →
    ∀ ρ : Fin μ → F, ligeroFullRel (derivedLigero ρ (MvPolynomial.eval ρ (scPoly V))) V

/-- Challenge-independent target relation for `composedSumcheckLigeroIOP`:
`V` is `RS[α, k]`-encoded, its Sumcheck polynomial sums to `x.claimedSum` over `{0, 1}^μ`, and
`V` satisfies `x.baseRel`. -/
@[expose] def composedRel {F : Type} [Field F] {μ dSc m nLin nQuad w n k : ℕ} {α : Fin n → F}
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F) : Prop :=
  (∀ row : Fin m, V row ∈ reedSolomon α k) ∧
  Cslib.Interactive.Sumcheck.partialSum (x.scPoly V) Fin.elim0 = x.claimedSum ∧
  x.baseRel V

/-- Finite oracle symbol alphabet for the composed `(μ + 3)`-round IOP:
Round `0` commits `colSym`, Rounds `1..μ` commit degree-`≤ dSc` Sumcheck polynomials `scPolySym`,
Round `μ + 1` commits `syncSym`, and Round `μ + 2` commits `respSym`. -/
inductive ComposedOracleSym (F : Type) (dSc m n rRep : ℕ) where
  /-- Round-0 Ligero column symbol (witness + `3 * rRep` blinding rows). -/
  | colSym (c : LigeroColSym F m rRep)
  /-- Sumcheck round univariate polynomial coefficients (`natDegree ≤ dSc`). -/
  | scPolySym (g : Fin (dSc + 1) → F)
  /-- Round-(μ + 1) synchronization symbol before Ligero batching challenges. -/
  | syncSym
  /-- Round-(μ + 2) Ligero response symbol `(pLdt, pDot, pQuad)`. -/
  | respSym (r : LigeroRespSym F n rRep)
  deriving DecidableEq

/-- `Fintype` instance for `ComposedOracleSym`. -/
instance instFintypeComposedOracleSym {F : Type} [Fintype F] {dSc m n rRep : ℕ} :
    Fintype (ComposedOracleSym F dSc m n rRep) :=
  Fintype.ofEquiv ((LigeroColSym F m rRep ⊕ (Fin (dSc + 1) → F)) ⊕ (Unit ⊕ LigeroRespSym F n rRep))
    { toFun := fun
        | Sum.inl (Sum.inl c) => .colSym c
        | Sum.inl (Sum.inr g) => .scPolySym g
        | Sum.inr (Sum.inl ()) => .syncSym
        | Sum.inr (Sum.inr r) => .respSym r
      invFun := fun
        | .colSym c => Sum.inl (Sum.inl c)
        | .scPolySym g => Sum.inl (Sum.inr g)
        | .syncSym => Sum.inr (Sum.inl ())
        | .respSym r => Sum.inr (Sum.inr r)
      left_inv := fun
        | Sum.inl (Sum.inl _) => rfl
        | Sum.inl (Sum.inr _) => rfl
        | Sum.inr (Sum.inl ()) => rfl
        | Sum.inr (Sum.inr _) => rfl
      right_inv := fun
        | .colSym _ => rfl
        | .scPolySym _ => rfl
        | .syncSym => rfl
        | .respSym _ => rfl }

/-- Unified public-coin challenge type for the composed `(μ + 3)`-round IOP:
each round samples a Sumcheck field element `scChal`, `rRep` Ligero batching triples `ligRep`,
and `t` column indices `colQuery` (consuming only the component belonging to that round). -/
structure ComposedChal (F : Type) (m nLin nQuad n rRep t : ℕ) where
  /-- Sumcheck field challenge `ρ_i : F` (consumed in Rounds `1..μ`). -/
  scChal : F
  /-- `rRep` Ligero batching triples (consumed in Round `μ + 1`). -/
  ligRep : Fin rRep → LigeroRepChal F m nLin nQuad
  /-- `t` shared extension column indices (consumed in Round `μ + 2`). -/
  colQuery : Fin t → Fin n
  deriving DecidableEq

/-- Bijection `ComposedChal ≃ F × ((Fin rRep → LigeroRepChal) × (Fin t → Fin n))`. -/
@[expose] def composedChalEquivSc (F : Type) (m nLin nQuad n rRep t : ℕ) :
    ComposedChal F m nLin nQuad n rRep t ≃
      F × ((Fin rRep → LigeroRepChal F m nLin nQuad) × (Fin t → Fin n)) where
  toFun c := (c.scChal, (c.ligRep, c.colQuery))
  invFun | (a, (b, q)) => ⟨a, b, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `ComposedChal`. -/
instance instFintypeComposedChal {F : Type} [Fintype F] {m nLin nQuad n rRep t : ℕ} :
    Fintype (ComposedChal F m nLin nQuad n rRep t) :=
  Fintype.ofEquiv _ (composedChalEquivSc F m nLin nQuad n rRep t).symm

/-- `Nonempty` instance for `ComposedChal`. -/
instance instNonemptyComposedChal {F : Type} [Nonempty F] {m nLin nQuad n rRep t : ℕ}
    [NeZero n] : Nonempty (ComposedChal F m nLin nQuad n rRep t) :=
  ⟨⟨Classical.arbitrary F, fun _ => Classical.arbitrary _, fun _ => ⟨0, NeZero.pos n⟩⟩⟩

/-- Marginal probability on `c.scChal` under uniform `ComposedChal`. -/
theorem toOuterMeasure_composedChal_sc {F : Type} [Fintype F] [Nonempty F]
    {m nLin nQuad n rRep t : ℕ} [NeZero n] (S : Set F) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure {c | c.scChal ∈ S} =
      (uniformOfFintype F).toOuterMeasure S :=
  toOuterMeasure_uniformOfFintype_fst (composedChalEquivSc F m nLin nQuad n rRep t) (· ∈ S)

/-- Marginal probability on `c.ligRep` under uniform `ComposedChal`. -/
theorem toOuterMeasure_composedChal_rep {F : Type} [Fintype F] [Nonempty F]
    {m nLin nQuad n rRep t : ℕ} [NeZero n] (S : Set (Fin rRep → LigeroRepChal F m nLin nQuad)) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure {c | c.ligRep ∈ S} =
      (uniformOfFintype (Fin rRep → LigeroRepChal F m nLin nQuad)).toOuterMeasure S :=
  let e : ComposedChal F m nLin nQuad n rRep t ≃
      (Fin rRep → LigeroRepChal F m nLin nQuad) × (F × (Fin t → Fin n)) :=
    { toFun := fun c => (c.ligRep, (c.scChal, c.colQuery))
      invFun := fun | (b, (a, q)) => ⟨a, b, q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Marginal probability on `c.colQuery` under uniform `ComposedChal`. -/
theorem toOuterMeasure_composedChal_col {F : Type} [Fintype F] [Nonempty F]
    {m nLin nQuad n rRep t : ℕ} [NeZero n] (S : Set (Fin t → Fin n)) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure {c | c.colQuery ∈ S} =
      (uniformOfFintype (Fin t → Fin n)).toOuterMeasure S :=
  let e : ComposedChal F m nLin nQuad n rRep t ≃
      (Fin t → Fin n) × (F × (Fin rRep → LigeroRepChal F m nLin nQuad)) :=
    { toFun := fun c => (c.colQuery, (c.scChal, c.ligRep))
      invFun := fun | (q, (a, b)) => ⟨a, b, q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Project a composed Round-0 oracle table to a `LigeroOracleSym` table for reuse of
`ligeroExtractFromTable`, `ligeroRepBadSet`, and `passingColsOfResp`. -/
@[expose] def projLigeroTable {F : Type} [Field F] {dSc m n rRep d : ℕ}
    (π₀ : OracleTable d (ComposedOracleSym F dSc m n rRep)) :
    OracleTable d (LigeroOracleSym F m n rRep) :=
  fun idx =>
    match π₀ idx with
    | .colSym c => Sum.inl c
    | _ => Sum.inl
        { uLdt := fun _ => 0, uDot := fun _ => 0, uQuad := fun _ => 0, uWit := fun _ => 0 }

/-- Straight-line witness extractor for `composedSumcheckLigeroIOP`: decodes Round `0` (`oracles 0`)
in the UDR without rewinding. -/
@[expose] noncomputable def composedIopExtract {F : Type} [Field F]
    {μ dSc m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d) (e : ℕ)
    (_x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (oracles : Fin (μ + 3) → OracleTable d (ComposedOracleSym F dSc m n rRep)) :
    Fin m → Fin n → F :=
  ligeroExtractFromTable α k hnd e (projLigeroTable (oracles ⟨0, by omega⟩))

/-- Fold Sumcheck round polynomials and challenges to obtain `(allChecksOk, currentClaim)`. -/
@[expose] noncomputable def scTraceFold {F : Type} [Field F] [DecidableEq F] {dSc : ℕ}
    (curClaim : F) : List (Option (Fin (dSc + 1) → F) × F) → Bool × F
  | [] => (true, curClaim)
  | (none, _) :: _ => (false, 0)
  | (some g, ρ) :: rest =>
      let p := polyOfCoeffs g
      if p.eval 0 + p.eval 1 = curClaim then scTraceFold (p.eval ρ) rest else (false, 0)

/-- Appending one Sumcheck round `(g?, ρ)` to `scTraceFold`. -/
theorem scTraceFold_append {F : Type} [Field F] [DecidableEq F] {dSc : ℕ} :
    ∀ (steps : List (Option (Fin (dSc + 1) → F) × F)) (init : F)
      (step : Option (Fin (dSc + 1) → F) × F),
      scTraceFold init (steps ++ [step]) =
        match scTraceFold init steps with
        | (false, _) => (false, 0)
        | (true, cur) =>
            match step with
            | (none, _) => (false, 0)
            | (some g, ρ) =>
                let p := polyOfCoeffs g
                if p.eval 0 + p.eval 1 = cur then (true, p.eval ρ) else (false, 0)
  | [], init, (none, _) => rfl
  | [], init, (some g, ρ) => rfl
  | (none, _) :: _, _, _ => rfl
  | (some g, ρ) :: rest, init, step => by
      dsimp only [List.cons_append, scTraceFold]
      by_cases h : (polyOfCoeffs g).eval 0 + (polyOfCoeffs g).eval 1 = init
      · simp only [h, ↓reduceIte]
        exact scTraceFold_append rest _ step
      · simp only [h, ↓reduceIte]

/-- Extract the optional Sumcheck polynomial at leaf `0` of an oracle table. -/
@[expose] def scPolyOfTable {F : Type} {dSc m n rRep d : ℕ}
    (π : OracleTable d (ComposedOracleSym F dSc m n rRep)) : Option (Fin (dSc + 1) → F) :=
  match π ⟨0, Nat.two_pow_pos d⟩ with
  | .scPolySym g => some g
  | _ => none

/-- Convert a list of Sumcheck challenges `List F` into a vector `Fin l.length → F`. -/
@[expose] def chalVecOfList {F : Type} (l : List F) : Fin l.length → F :=
  fun i => l[i.val]

/-- Appending a single element to `chalVecOfList` matches `Fin.snoc`. -/
theorem chalVecOfList_append_singleton {F : Type} (l : List F) (z : F)
    (i : Fin (l ++ [z]).length) :
    chalVecOfList (l ++ [z]) i =
      Fin.snoc (α := fun _ => F) (chalVecOfList l) z ⟨i.val, by
        simpa only [List.length_append, List.length_singleton] using i.isLt⟩ := by
  dsimp only [chalVecOfList]
  by_cases hi : i.val < l.length
  · rw [List.getElem_append_left hi]
    have hcast : (⟨i.val, by simpa only [List.length_append, List.length_singleton] using i.isLt⟩ :
        Fin (l.length + 1)) = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc]
    rfl
  · have heq : i.val = l.length := by
      have hlt := i.isLt
      simp only [List.length_append, List.length_singleton] at hlt
      omega
    have hlast : (⟨i.val, by simpa only [List.length_append, List.length_singleton] using i.isLt⟩ :
        Fin (l.length + 1)) = Fin.last l.length := Fin.ext heq
    rw [hlast, Fin.snoc_last, List.getElem_append_right (by omega)]
    simp only [heq, Nat.sub_self, List.getElem_singleton]

/-- Extract the Sumcheck `(g?, ρ)` steps from the tail of a prefix after Round `0`. -/
@[expose] def scStepsOfTail {F : Type} {dSc m nLin nQuad n rRep t d : ℕ}
    (tail : List (OracleTable d (ComposedOracleSym F dSc m n rRep) ×
      ComposedChal F m nLin nQuad n rRep t)) :
    List (Option (Fin (dSc + 1) → F) × F) :=
  tail.map fun p => (scPolyOfTable p.1, p.2.scChal)

/-- Extract the optional Sumcheck polynomial from a single composed oracle symbol. -/
@[expose] def scPolyOfSym {F : Type} {dSc m n rRep : ℕ} :
    ComposedOracleSym F dSc m n rRep → Option (Fin (dSc + 1) → F)
  | .scPolySym g => some g
  | _ => none

/-- **Composed `(μ + 3)`-Round Sumcheck + Full Ligero `PublicCoinIOP`**:
Round `0` commits the Ligero tableau (`masks`), Rounds `1..μ` run degree-`≤ dSc` Sumcheck,
Round `μ + 1` receives `rRep` Ligero batching challenges for `derivedLigero ρ claim_μ`, and
Round `μ + 2` sends `(pLdt, pDot, pQuad)` checked at `t` columns strictly in `[0, n)`. -/
@[expose] noncomputable def composedSumcheckLigeroIOP {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep) :
    PublicCoinIOP (μ + 3) d (ComposedStmt F μ dSc m nLin nQuad w n k α) (Fin m → Fin n → F)
      (ComposedOracleSym F dSc m n rRep) (ComposedChal F m nLin nQuad n rRep t) where
  proveRound j x wit prev :=
    if h0 : j.val = 0 then
      fun idx =>
        if h : idx.val < n then
          let colIdx : Fin n := ⟨idx.val, h⟩
          .colSym
            { uLdt := fun r => masks.uLdt r colIdx
              uDot := fun r => masks.uDot r colIdx
              uQuad := fun r => masks.uQuad r colIdx
              uWit := fun row => wit row colIdx }
        else .syncSym
    else if hsc : j.val ≤ μ then
      let rVec : Fin (j.val - 1) → F := fun idx =>
        (prev ⟨idx.val + 1, by omega⟩).scChal
      let g := coeffsOfPoly dSc (Cslib.Interactive.Sumcheck.roundPoly (x.scPoly wit) rVec)
      fun _ => .scPolySym g
    else if hsync : j.val = μ + 1 then
      fun _ => .syncSym
    else
      let ρ : Fin μ → F := fun idx => (prev ⟨idx.val + 1, by omega⟩).scChal
      let xLig := x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly wit))
      let cRep := (prev ⟨μ + 1, by omega⟩).ligRep
      fun _ => .respSym (ligeroHonestResp xLig wit masks cRep)
  queries _ chals :=
    (List.ofFn fun i : Fin μ => (⟨i.val + 1, by omega⟩, ⟨0, Nat.two_pow_pos d⟩)) ++
    [(⟨μ + 2, by omega⟩, ⟨0, Nat.two_pow_pos d⟩)] ++
    (List.ofFn fun q : Fin t =>
      (⟨0, by omega⟩, ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
        lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩))
  decide x chals ans :=
    if hlen : ans.length = μ + 1 + t then
      let scSteps : List (Option (Fin (dSc + 1) → F) × F) :=
        List.ofFn fun i : Fin μ =>
          (scPolyOfSym (ans[i.val]'(by omega)), (chals ⟨i.val + 1, by omega⟩).scChal)
      let scRes := scTraceFold x.claimedSum scSteps
      if !scRes.1 then false
      else
        match ans[μ]'(by omega) with
        | .respSym resp =>
          let ρ : Fin μ → F := fun i => (chals ⟨i.val + 1, by omega⟩).scChal
          let xLig := x.derivedLigero ρ scRes.2
          let cRep := (chals ⟨μ + 1, by omega⟩).ligRep
          let qIdx := (chals ⟨μ + 2, by omega⟩).colQuery
          @decide (ligeroRespValid xLig cRep resp) (Classical.propDecidable _) &&
            @decide (∀ q : Fin t,
              match ans[μ + 1 + q.val]'(by omega) with
              | .colSym col => ligeroColCheck xLig cRep resp col (qIdx q)
              | _ => False) (Classical.propDecidable _)
        | _ => false
    else false

/-- **Merkle padding-leaf rejection** for `composedSumcheckLigeroIOP`: every Round-0 query
has index strictly less than `n`. -/
theorem composedSumcheckLigeroIOP_queries_no_padding {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) {idx : Fin (2 ^ d)}
    (hmem : (⟨0, by omega⟩, idx) ∈ (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m)
      (nLin := nLin) (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t)
      α hnd masks).queries x chals) :
    idx.val < n := by
  simp only [composedSumcheckLigeroIOP, List.mem_append, List.mem_ofFn, List.mem_singleton,
    Prod.mk.injEq] at hmem
  rcases hmem with (⟨i, hi⟩ | ⟨h0, _⟩) | ⟨q, hq⟩
  · exfalso
    have hval : i.val + 1 = 0 := congrArg Fin.val hi.1
    omega
  · exfalso
    have hval : 0 = μ + 2 := congrArg Fin.val h0
    omega
  · have hidx : idx = ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
        lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩ := hq.2.symm
    rw [hidx]
    exact ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt

/-- Exact query list length of `composedSumcheckLigeroIOP`: `μ + 1 + t`. -/
theorem composedSumcheckLigeroIOP_queries_length {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) :
    ((composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin) (nQuad := nQuad)
      (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks).queries x chals).length =
      μ + 1 + t := by
  simp only [composedSumcheckLigeroIOP, List.length_append, List.length_ofFn, List.length_singleton]

/-- **Concrete verifier Merkle query bound**: for any BCS proof whose openings have
authentication path length `≤ d`, `bcsVerifyROM` makes at most `(μ + 1 + t) * (d + 1)` Merkle hash
queries (discharging the verifier cost hypothesis directly without assumptions). -/
theorem composedSumcheckLigeroIOP_verify_cost {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (encSym : ComposedOracleSym F dSc m n rRep → List Bool)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (prf : BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))
    (hops : ∀ op ∈ prf.openings, op.path.length ≤ d) :
    Cslib.OracleComp.IsCostBounded bcsMTCost
      (bcsVerifyROM (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks) encSym x prf)
      ((μ + 1 + t) * (d + 1)) :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le _ encSym x prf
    (fun chals => le_of_eq (composedSumcheckLigeroIOP_queries_length α hnd masks x chals))
    hops

private theorem scTraceFold_honest {F : Type} [Field F] [DecidableEq F] {μ dSc : ℕ}
    (P : MvPolynomial (Fin μ) F) (hdeg : ∀ j : Fin μ, P.degreeOf j ≤ dSc) (ρ : Fin μ → F) :
    ∀ (m : ℕ) (hm : m ≤ μ),
      scTraceFold (Cslib.Interactive.Sumcheck.partialSum P Fin.elim0)
        (List.ofFn fun i : Fin m =>
          (some (coeffsOfPoly dSc (Cslib.Interactive.Sumcheck.roundPoly P
            (fun j : Fin i.val => ρ ⟨j.val, by omega⟩))), ρ ⟨i.val, by omega⟩)) =
        (true, Cslib.Interactive.Sumcheck.partialSum P (fun j : Fin m => ρ ⟨j.val, by omega⟩))
  | 0, _ => by
      simp only [List.ofFn_zero, scTraceFold]
      exact congrArg (true, ·) (congrArg _ (Subsingleton.elim _ _))
  | m + 1, hm => by
      rw [List.ofFn_succ_last, scTraceFold_append]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [scTraceFold_honest P hdeg ρ m (by omega)]
      set rPref : Fin m → F := fun j => ρ ⟨j.val, by omega⟩
      have hndeg : (Cslib.Interactive.Sumcheck.roundPoly P rPref).natDegree ≤ dSc :=
        Cslib.Interactive.Sumcheck.natDegree_roundPoly_le dSc P hdeg (by omega) rPref
      dsimp only
      rw [polyOfCoeffs_coeffsOfPoly hndeg,
        Cslib.Interactive.Sumcheck.roundPoly_eval_zero_add_one P (by omega) rPref]
      simp only [↓reduceIte, Cslib.Interactive.Sumcheck.eval_roundPoly_eq]
      congr 2
      funext j
      by_cases hj : j.val < m
      · rw [show j = Fin.castSucc ⟨j.val, hj⟩ from Fin.ext rfl, Fin.snoc_castSucc]
        rfl
      · rw [show j = Fin.last m from Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega),
          Fin.snoc_last]
        rfl

/-- **Perfect blinded completeness** of `composedSumcheckLigeroIOP` for any blinding masks `masks`
valid across derived Ligero statements (e.g. `zeroBlinding` or any shared valid masks). -/
theorem composedSumcheckLigeroIOP_complete_of_masks {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (hV : composedRel x V)
    (hmasks : ∀ ρ : Fin μ → F,
      ValidLigeroMasks (x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly V))) masks)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) :
    iopVerify (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
      x chals
      (iopProverOracles (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
        x V chals) = true := by
  rcases hV with ⟨hVrs, hVsum, hVbase⟩
  let iop := composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
    (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks
  set ρ : Fin μ → F := fun i => (chals ⟨i.val + 1, by omega⟩).scChal
  set xLig := x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly V))
  set cRep := (chals ⟨μ + 1, by omega⟩).ligRep
  set qIdx := (chals ⟨μ + 2, by omega⟩).colQuery
  let scAns : List (ComposedOracleSym F dSc m n rRep) := List.ofFn fun i : Fin μ =>
    .scPolySym (coeffsOfPoly dSc (Cslib.Interactive.Sumcheck.roundPoly (x.scPoly V)
      (fun j : Fin i.val => ρ ⟨j.val, by omega⟩)))
  let respAns : ComposedOracleSym F dSc m n rRep := .respSym (ligeroHonestResp xLig V masks cRep)
  let colAns : List (ComposedOracleSym F dSc m n rRep) := List.ofFn fun q : Fin t => .colSym
    ⟨fun r => masks.uLdt r (qIdx q), fun r => masks.uDot r (qIdx q),
      fun r => masks.uQuad r (qIdx q), fun row => V row (qIdx q)⟩
  have hAns : iopAnswers iop x chals (iopProverOracles iop x V chals) =
      scAns ++ [respAns] ++ colAns := by
    simp only [iopAnswers, iop, composedSumcheckLigeroIOP, List.map_append, List.map_ofFn,
      List.map_cons, List.map_nil, Function.comp_def, iopProverOracles, prefixChallenges]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) ?_)
      (congrArg List.ofFn (funext fun q => by simp only [(qIdx q).isLt, ↓reduceDIte, qIdx]))
    · simp only [show ¬ (i.val + 1 = 0) by omega, show i.val + 1 ≤ μ by omega, ↓reduceDIte]
      rfl
    · simp only [show ¬ (μ + 2 = 0) by omega, show ¬ (μ + 2 ≤ μ) by omega,
        show ¬ (μ + 2 = μ + 1) by omega, ↓reduceDIte]
      rfl
  have hScLen : scAns.length = μ := List.length_ofFn
  have h12Len : (scAns ++ [respAns]).length = μ + 1 := by
    simp only [List.length_append, hScLen, List.length_singleton]
  have hlen : (scAns ++ [respAns] ++ colAns).length = μ + 1 + t := by
    simp only [List.length_append, h12Len, List.length_ofFn, colAns]
  have hfold : scTraceFold x.claimedSum (List.ofFn fun i : Fin μ =>
      (scPolyOfSym ((scAns ++ [respAns] ++ colAns)[i.val]'(by omega)),
        (chals ⟨i.val + 1, by omega⟩).scChal)) = (true, MvPolynomial.eval ρ (x.scPoly V)) := by
    rw [← hVsum, ← Cslib.Interactive.Sumcheck.partialSum_self (x.scPoly V) ρ,
      ← scTraceFold_honest (x.scPoly V) (x.hScDeg V hVrs) ρ μ le_rfl]
    refine congrArg (scTraceFold _) (congrArg List.ofFn (funext fun i => ?_))
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    simp only [scAns, List.getElem_ofFn, scPolyOfSym]
    rfl
  have hresp : (scAns ++ [respAns] ++ colAns)[μ]'(by omega) =
      .respSym (ligeroHonestResp xLig V masks cRep) := by
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp only [hScLen, Nat.sub_self, List.getElem_singleton, respAns]
  rw [iopVerify, hAns]
  dsimp only [composedSumcheckLigeroIOP]
  rw [dite_eq_left_of_eq_true (eq_true hlen), hfold]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hresp, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨ligeroHonestResp_valid xLig (x.hComplete V hVrs hVsum hVbase ρ) (hmasks ρ) cRep,
    fun q => ?_⟩
  rw [List.getElem_append_right (by omega)]
  simp only [h12Len, Nat.add_sub_cancel_left, colAns, List.getElem_ofFn]
  intro r
  refine ⟨?_, rfl, rfl⟩
  simp only [ligeroHonestResp, affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, cRep, qIdx, Fin.eta]

/-- **Perfect `IOPCompleteness`** of `composedSumcheckLigeroIOP` with `zeroBlinding`. -/
theorem composedSumcheckLigeroIOP_complete {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d) :
    IOPCompleteness (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd)
      composedRel :=
  fun x V hV chals =>
    composedSumcheckLigeroIOP_complete_of_masks α hnd (zeroBlinding F n rRep) x V hV
      (fun _ => validLigeroMasks_zero _) chals

-- Non-vacuity checks exercising bit-list codec round-trip, length, and coefficient round-trip.
private example :
    decodeNatBits (encodeNatBits 4 11) = 11 ∧
    Function.LeftInverse (fintypeDecSym false) (fintypeEncSym (Sym := Bool)) ∧
    (fintypeEncSym true).length = 2 :=
  ⟨decodeNatBits_encodeNatBits 4 11 (by decide), fintypeDecSym_leftInverse false,
    by rw [length_fintypeEncSym, Fintype.card_bool]⟩

end ComposedDef

end Cslib.Crypto.Protocols.Ligero
