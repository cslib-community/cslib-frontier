/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Probability.KWiseIndependent.ReducedLimbs
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Shared Trinomial-Field Horner Engine and `FramedTriple` Contract

Defines the pure limb-arithmetic lemmas, the 13-word runtime environment (`HornerEnv`), the
limb-accessor bundle (`HornerOps`), the parameterized Horner step programs
(`innerClmulStepProg`, `outerClmulStepProg`, `reduceAddStepProg`, `hornerStepBodyProg`,
`hornerStepProg`), and the abstract `Memory.FramedTriple` verification engine (`HornerContract`,
`hornerStepProg_framedTriple`, `hornerLoopProg_framedTriple`) evaluating `trinomialPolyEval`.

## Main definitions

* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.ClmulLimbBounds`: named bounds for
  the table index and `c`-bit limb split of `clmul u v`.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.HornerEnv`, `encHornerEnv`,
  `HornerOps`: 13-word shared environment, register encoding, and limb-accessor bundle.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.innerClmulStepProg`,
  `outerClmulStepProg`, `reduceAddStepProg`, `hornerStepBodyProg`, `hornerStepProg`: shared Horner
  step programs parameterized by `HornerOps`.
* `Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.HornerCosts`, `HornerContract`:
  abstract query-cost bundle and `Memory.FramedTriple` contract for a `HornerOps` client.

## Main results

* `clmul_limb_bounds`, `getLimb_reduceTrinomialCode_low_of_mul`,
  `getLimb_reduceTrinomialCode_high_of_mul`, `getLimb_eq_zero_of_lt_pow`,
  `reduceAddStep_high_limb_eq`, `val_equivFin_zero`: limb-level carryless-product and 4-block
  trinomial-reduction identities.
* `innerClmulLoop_framedTriple`, `outerClmulLoop_framedTriple`, `reduceAddLoop_framedTriple`:
  `FramedTriple` specifications for the three inner loops of a Horner step.
* `hornerStepProg_framedTriple`, `hornerLoopProg_framedTriple`: parameterized `FramedTriple`
  single-step and `k`-step Horner loop theorems evaluating `trinomialPolyEval`.

## Implementation notes

The step programs (`innerClmulStepProg`, `outerClmulStepProg`, `reduceAddStepProg`,
`hornerStepBodyProg`, `hornerStepProg`) are marked `@[expose]` so that
`RuntimeReducedKWise.Horner.Realization` can certify them via `realize` and
`RuntimeReducedKWise.Horner.ReducedKWise` can equate `hornerStepGenProg` with the specialized
shared step without duplicating the `Memory.FramedTriple` proof.

## References

* [BenderFarachColtonKuszmaulKuszmaul2024]
* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.Probability

/-! ## Section 1: Pure limb-arithmetic and trinomial-reduction lemmas -/

/-- Named bounds on the table lookup index and `c`-bit limb split of `clmul u v`. -/
structure ClmulLimbBounds (b c u v : ℕ) : Prop where
  /-- Packed table index `(u <<< b) + v` fits in `2 * b` bits. -/
  tabIdx_lt : (u <<< b) + v < 2 ^ (2 * b)
  /-- Carryless product `clmul u v` fits in `2 * c` bits. -/
  clmul_lt : clmul u v < 2 ^ (2 * c)
  /-- Low `c`-bit limb `clmul u v &&& (2 ^ c - 1)` fits in `c` bits. -/
  lo_lt : (clmul u v &&& (2 ^ c - 1)) < 2 ^ c
  /-- High `c`-bit limb `clmul u v >>> c` fits in `c` bits. -/
  hi_lt : (clmul u v >>> c) < 2 ^ c

/-- Bounds and `c`-bit limb split of `clmul u v` when `u, v < 2 ^ c` and `c ≤ b`. -/
theorem clmul_limb_bounds {b c u v : ℕ} (hc_le : c ≤ b)
    (hu : u < 2 ^ c) (hv : v < 2 ^ c) : ClmulLimbBounds b c u v := by
  have hcl : clmul u v < 2 ^ (2 * c) := clmul_lt_two_pow_two_mul hu hv
  have hu_b : u < 2 ^ b := hu.trans_le (Nat.pow_le_pow_right two_pos hc_le)
  have hv_b : v < 2 ^ b := hv.trans_le (Nat.pow_le_pow_right two_pos hc_le)
  have htab : (u <<< b) + v < 2 ^ (2 * b) := by
    rw [Nat.shiftLeft_eq, Nat.two_mul, pow_add, Nat.mul_comm (2 ^ b)]
    simpa only [Nat.mul_comm (2 ^ b)] using Nat.mul_add_lt_mul_of_lt_of_lt hu_b hv_b
  have hhi : (clmul u v >>> c) < 2 ^ c := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rwa [← pow_add, ← two_mul])
  exact ⟨htab, hcl, Nat.and_two_pow_sub_one_lt _ _, hhi⟩

/-- Low-half limb (`m < L₀`) of `reduceTrinomialCode t P` when `L₀ * c = 3 ^ t`. -/
theorem getLimb_reduceTrinomialCode_low_of_mul {t c L₀ P m : ℕ}
    (hmul : L₀ * c = 3 ^ t) (hm : m < L₀) :
    getLimb c (reduceTrinomialCode t P) m =
      (getLimb c P m ^^^ getLimb c P (3 * L₀ + m)) ^^^ getLimb c P (2 * L₀ + m) := by
  have h1 : 3 ^ t = L₀ * c := hmul.symm
  have h2 : 2 * 3 ^ t = (2 * L₀) * c := by
    rw [h1]
    ring
  have h3 : 3 * 3 ^ t = (3 * L₀) * c := by
    rw [h1]
    ring
  dsimp only [reduceTrinomialCode]
  rw [h3, h2, h1, getLimb_xor, getLimb_xor, getLimb_xor, getLimb_and_low (by omega : m < 2 * L₀),
    getLimb_shiftRight_mul, getLimb_and_low hm, getLimb_shiftRight_mul,
    getLimb_shiftLeft_mul_low c _ hm, Nat.xor_zero]

/-- High-half limb (`L₀ + m`) of `reduceTrinomialCode t P` when `L₀ * c = 3 ^ t`. -/
theorem getLimb_reduceTrinomialCode_high_of_mul {t c L₀ P m : ℕ}
    (hmul : L₀ * c = 3 ^ t) (hm : m < L₀) :
    getLimb c (reduceTrinomialCode t P) (L₀ + m) =
      (getLimb c P (L₀ + m) ^^^ getLimb c P (4 * L₀ + m)) ^^^ getLimb c P (2 * L₀ + m) := by
  have h1 : 3 ^ t = L₀ * c := hmul.symm
  have h2 : 2 * 3 ^ t = (2 * L₀) * c := by
    rw [h1]
    ring
  have h3 : 3 * 3 ^ t = (3 * L₀) * c := by
    rw [h1]
    ring
  have h4 : 3 * L₀ + (L₀ + m) = 4 * L₀ + m := by ring
  dsimp only [reduceTrinomialCode]
  rw [h3, h2, h1, getLimb_xor, getLimb_xor, getLimb_xor,
    getLimb_and_low (by omega : L₀ + m < 2 * L₀), getLimb_shiftRight_mul,
    getLimb_and_high c _ (Nat.le_add_right L₀ m), Nat.xor_zero, getLimb_shiftLeft_mul_add,
    getLimb_and_low hm, getLimb_shiftRight_mul, h4]

/-- Any `c`-bit limb at index `d ≥ n` vanishes when `P < 2 ^ (n * c)`. -/
theorem getLimb_eq_zero_of_lt_pow {c d P n : ℕ} (hP : P < 2 ^ (n * c)) (hd : n ≤ d) :
    getLimb c P d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_getLimb, Nat.zero_testBit]
  have hnc : n * c ≤ d * c := Nat.mul_le_mul_right c hd
  have hlt : P < 2 ^ (d * c + k) :=
    hP.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

/-- High-half (`L₀ ≤ m < 2 * L₀`) trinomial reduction plus seed limb equals the target limb. -/
theorem reduceAddStep_high_limb_eq {t c L₀ P seed m : ℕ}
    (hmul : L₀ * c = 3 ^ t) (hP : P < 2 ^ (4 * L₀ * c)) (hge : ¬m < L₀) (hm : m < 2 * L₀) :
    (getLimb c P m ^^^ getLimb c P (L₀ + m)) ^^^ getLimb c seed m =
      getLimb c (reduceTrinomialCode t P ^^^ seed) m := by
  have hm' : m - L₀ < L₀ := by omega
  have hadd1 : L₀ + (m - L₀) = m := by omega
  have hadd2 : 2 * L₀ + (m - L₀) = L₀ + m := by omega
  have hz4 : getLimb c P (4 * L₀ + (m - L₀)) = 0 :=
    getLimb_eq_zero_of_lt_pow hP (by omega)
  have heq := getLimb_reduceTrinomialCode_high_of_mul (P := P) hmul hm'
  rw [hadd1, hz4, Nat.xor_zero, hadd2] at heq
  rw [getLimb_xor, heq]

/-- `TrinomialField.equivFin t 0` has integer representative `0`. -/
theorem val_equivFin_zero (t : ℕ) : (TrinomialField.equivFin t 0).val = 0 := by
  have h := TrinomialField.val_equivFin_add t 0 0
  rw [add_zero, Nat.xor_self] at h
  exact h

/-! ## Section 2: Shared Horner environment, accessor bundle, and step programs -/

/-- Shared 13-word runtime environment for parameterized trinomial-field Horner evaluation. -/
structure HornerEnv where
  /-- Effective limb bit-width `c`. -/
  c : ℕ
  /-- Limb bit-mask `2 ^ c - 1`. -/
  maskC : ℕ
  /-- Table lookup shift `bShift` (`c` for raw tables, `bTri` for Four-Russians tables). -/
  bShift : ℕ
  /-- Half-field limb count `L₀`. -/
  L0 : ℕ
  /-- Polynomial degree bound `k`. -/
  k : ℕ
  /-- Evaluation point `rVal`. -/
  rVal : ℕ
  /-- Client auxiliary word 0. -/
  aux0 : ℕ
  /-- Client auxiliary word 1. -/
  aux1 : ℕ
  /-- Client auxiliary word 2. -/
  aux2 : ℕ
  /-- Client auxiliary word 3. -/
  aux3 : ℕ
  /-- Client auxiliary word 4. -/
  aux4 : ℕ
  /-- Client auxiliary word 5. -/
  aux5 : ℕ
  /-- Client auxiliary word 6. -/
  aux6 : ℕ
  deriving DecidableEq

/-- Faithful 13-word register encoding of `HornerEnv`. -/
word_enc_structure encHornerEnv : HornerEnv where
  c : wordWords, maskC : wordWords, bShift : wordWords, L0 : wordWords,
  k : wordWords, rVal : wordWords,
  aux0 : wordWords, aux1 : wordWords, aux2 : wordWords, aux3 : wordWords,
  aux4 : wordWords, aux5 : wordWords, aux6 : wordWords

instance : WordEncoding HornerEnv := ⟨13, encHornerEnv⟩

/-- Client limb-accessor and product-zeroing bundle parameterizing the shared Horner engine. -/
structure HornerOps where
  /-- Read accumulator limb `m` (`< 2 * L0`). -/
  readAcc : HornerEnv × ℕ → Memory.Prog ℕ
  /-- Write `val` into accumulator limb `m` (`< 2 * L0`). -/
  writeAcc : (HornerEnv × ℕ) × ℕ → Memory.Prog Unit
  /-- Read product limb `d` (`< 4 * L0`). -/
  readProd : HornerEnv × ℕ → Memory.Prog ℕ
  /-- Write `val` into product limb `d` (`< 4 * L0`). -/
  writeProd : (HornerEnv × ℕ) × ℕ → Memory.Prog Unit
  /-- Read `clmul uLimb vLimb` (`< 2 ^ (2 * c)`) at table index `(uLimb <<< bShift) + vLimb`. -/
  readClmul : HornerEnv × ℕ → Memory.Prog ℕ
  /-- Read seed limb `m` (`< 2 * L0`) of coefficient `coeffIdx` (`< k`). -/
  readSeedLimb : (HornerEnv × ℕ) × ℕ → Memory.Prog ℕ
  /-- Zero all `4 * L0` product limbs. -/
  zeroProd : HornerEnv → Memory.Prog Unit
  /-- Unconditional nonzero query charge for `readAcc`. -/
  readAcc_cost : ∀ x s, 1 ≤ memoryCost (readAcc x) s
  /-- Unconditional nonzero query charge for `readClmul`. -/
  readClmul_cost : ∀ x s, 1 ≤ memoryCost (readClmul x) s
  /-- Unconditional nonzero query charge for `readSeedLimb`. -/
  readSeedLimb_cost : ∀ x s, 1 ≤ memoryCost (readSeedLimb x) s
  /-- Unconditional nonzero query charge for `zeroProd`. -/
  zeroProd_cost : ∀ x s, 1 ≤ memoryCost (zeroProd x) s

/-- Shared inner carryless-multiplication step over `ops`. -/
@[expose] def innerClmulStepProg (ops : HornerOps) :
    (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((env, (i, uLimb)), (m, curR)) => do
    let vLimb := curR &&& env.maskC
    let idx := (uLimb <<< env.bShift) + vLimb
    let cl ← ops.readClmul (env, idx)
    let lo := cl &&& env.maskC
    let hi := cl >>> env.c
    let im := i + m
    let old0 ← ops.readProd (env, im)
    ops.writeProd ((env, im), old0 ^^^ lo)
    let old1 ← ops.readProd (env, im + 1)
    ops.writeProd ((env, im + 1), old1 ^^^ hi)
    pure (m + 1, curR >>> env.c)

/-- Shared outer carryless-multiplication step over `ops`. -/
@[expose] def outerClmulStepProg (ops : HornerOps) : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, i) => do
    let uLimb ← ops.readAcc (env, i)
    let _ ← iterate (innerClmulStepProg ops) (env, (i, uLimb)) (2 * env.L0) (0, env.rVal)
    pure (i + 1)

/-- Shared 4-block trinomial-reduction and seed-addition step over `ops`. -/
@[expose] def reduceAddStepProg (ops : HornerOps) : (HornerEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, coeffIdx), m) => do
    let seedLimb ← ops.readSeedLimb ((env, coeffIdx), m)
    let L₀ := env.L0
    let p0 ← ops.readProd (env, m)
    let redLimb ←
      if m < L₀ then do
        let p3 ← ops.readProd (env, 3 * L₀ + m)
        let p2 ← ops.readProd (env, 2 * L₀ + m)
        pure ((p0 ^^^ p3) ^^^ p2)
      else do
        let p1 ← ops.readProd (env, L₀ + m)
        pure (p0 ^^^ p1)
    ops.writeAcc ((env, m), redLimb ^^^ seedLimb)
    pure (m + 1)

/-- Post-zeroing Horner body (`outerClmulStepProg` followed by `reduceAddStepProg`). -/
@[expose] def hornerStepBodyProg (ops : HornerOps) : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, j) => do
    let _ ← iterate (outerClmulStepProg ops) env (2 * env.L0) 0
    let coeffIdx := env.k - 1 - j
    let _ ← iterate (reduceAddStepProg ops) (env, coeffIdx) (2 * env.L0) 0
    pure (j + 1)

/-- Shared single Horner polynomial evaluation step over `ops`. -/
@[expose] def hornerStepProg (ops : HornerOps) : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, j) => do
    ops.zeroProd env
    hornerStepBodyProg ops (env, j)

/-! ## Section 3: Shared `Memory.FramedTriple` engine -/

/-- Query cost bounds bundled for a `HornerOps` contract. -/
structure HornerCosts where
  /-- Cost of `readAcc`. -/
  cReadAcc : ℕ
  /-- Cost of `writeAcc`. -/
  cWriteAcc : ℕ
  /-- Cost of `readProd`. -/
  cReadProd : ℕ
  /-- Cost of `writeProd`. -/
  cWriteProd : ℕ
  /-- Cost of `readClmul`. -/
  cReadClmul : ℕ
  /-- Cost of `readSeedLimb`. -/
  cReadSeed : ℕ
  /-- Cost of `zeroProd`. -/
  cZero : ℕ

/-- Abstract `Memory.FramedTriple` contract for a `HornerOps` instance at word width `w`,
trinomial exponent `tStep`, scratch footprint `S`, and fixed environment `env`. -/
structure HornerContract (ops : HornerOps) (w tStep : ℕ) (S : Set ℕ) (env : HornerEnv) where
  /-- Read accumulator limb `m` from memory. -/
  accAt : (ℕ → ℕ) → ℕ → ℕ
  /-- Read product limb `d` from memory. -/
  prodAt : (ℕ → ℕ) → ℕ → ℕ
  /-- Client state invariant (frontier bounds, table/seed representation, well-formedness). -/
  Inv : Memory.State → Prop
  /-- Reference seed coefficients in `Fin (2 ^ (2 * 3 ^ tStep))`. -/
  θ : Fin env.k → Fin (2 ^ (2 * 3 ^ tStep))
  /-- Per-operation query cost bounds. -/
  costs : HornerCosts
  /-- Word width is positive. -/
  hw_pos : 0 < w
  /-- Limb bit-width `c` is positive. -/
  hc_pos : 0 < env.c
  /-- Limb bit-width `c` does not exceed table shift `bShift`. -/
  hc_le_b : env.c ≤ env.bShift
  /-- Double table shift `2 * bShift` is strictly less than the word width `w`. -/
  h2b_lt_w : 2 * env.bShift < w
  /-- `env.maskC` equals `2 ^ env.c - 1`. -/
  hmc : env.maskC = 2 ^ env.c - 1
  /-- Half-field limb count `L₀` is positive. -/
  hL0_pos : 0 < env.L0
  /-- `L₀ * c = 3 ^ tStep`, partitioning the field degree into `2 * L₀` limbs. -/
  hmul : env.L0 * env.c = 3 ^ tStep
  /-- Evaluation point `rVal` fits in a `w`-bit word. -/
  hr_fit : Fits w env.rVal
  /-- Evaluation point `rVal` lies in `Fin (2 ^ (2 * 3 ^ tStep))`. -/
  hr_deg : env.rVal < 2 ^ (2 * 3 ^ tStep)
  /-- `FramedTriple` specification for reading accumulator limb `m`. -/
  readAcc_ft : ∀ {t m}, Inv t → m < 2 * env.L0 →
    Memory.FramedTriple w t (ops.readAcc (env, m)) costs.cReadAcc ∅ fun r t' =>
      r = accAt t.mem m ∧ t' = t
  /-- `FramedTriple` specification for writing accumulator limb `m`. -/
  writeAcc_ft : ∀ {t m val}, Inv t → m < 2 * env.L0 → val < 2 ^ env.c →
    Memory.FramedTriple w t (ops.writeAcc ((env, m), val)) costs.cWriteAcc S fun _ t' =>
      Inv t' ∧ t'.frontier = t.frontier ∧ (∀ d < 4 * env.L0, prodAt t'.mem d = prodAt t.mem d) ∧
      ∀ i < 2 * env.L0, accAt t'.mem i = if i = m then val else accAt t.mem i
  /-- `FramedTriple` specification for reading product limb `d`. -/
  readProd_ft : ∀ {t d}, Inv t → d < 4 * env.L0 →
    Memory.FramedTriple w t (ops.readProd (env, d)) costs.cReadProd ∅ fun r t' =>
      r = prodAt t.mem d ∧ t' = t
  /-- `FramedTriple` specification for writing product limb `d`. -/
  writeProd_ft : ∀ {t d val}, Inv t → d < 4 * env.L0 → val < 2 ^ env.c →
    Memory.FramedTriple w t (ops.writeProd ((env, d), val)) costs.cWriteProd S fun _ t' =>
      Inv t' ∧ t'.frontier = t.frontier ∧ (∀ i < 2 * env.L0, accAt t'.mem i = accAt t.mem i) ∧
      ∀ j < 4 * env.L0, prodAt t'.mem j = if j = d then val else prodAt t.mem j
  /-- `FramedTriple` specification for carryless-multiplication table lookup. -/
  readClmul_ft : ∀ {t u v}, Inv t → u < 2 ^ env.c → v < 2 ^ env.c →
    Memory.FramedTriple w t (ops.readClmul (env, (u <<< env.bShift) + v)) costs.cReadClmul ∅
      fun r t' => r = clmul u v ∧ t' = t
  /-- `FramedTriple` specification for reading limb `m` of seed coefficient `coeffIdx`. -/
  readSeed_ft : ∀ {t} (coeffIdx : Fin env.k) {m}, Inv t → m < 2 * env.L0 →
    Memory.FramedTriple w t (ops.readSeedLimb ((env, coeffIdx.val), m)) costs.cReadSeed ∅
      fun r t' => r = getLimb env.c (θ coeffIdx).val m ∧ t' = t
  /-- `FramedTriple` specification for zeroing all `4 * env.L0` product limbs. -/
  zeroProd_ft : ∀ {t}, Inv t →
    Memory.FramedTriple w t (ops.zeroProd env) costs.cZero S fun _ t' =>
      Inv t' ∧ t'.frontier = t.frontier ∧ (∀ i < 2 * env.L0, accAt t'.mem i = accAt t.mem i) ∧
      ∀ d < 4 * env.L0, prodAt t'.mem d = 0

namespace HornerContract

section
variable {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}

/-- Limb width `env.c` is strictly less than word width `w`. -/
theorem hc_lt_w (C : HornerContract ops w tStep S env) : env.c < w := by
  have := C.hc_pos
  have := C.hc_le_b
  have := C.h2b_lt_w
  omega

/-- Full accumulator bit-width `2 * env.L0 * env.c` equals the trinomial degree `2 * 3 ^ tStep`. -/
theorem two_L0_c (C : HornerContract ops w tStep S env) : 2 * env.L0 * env.c = 2 * 3 ^ tStep := by
  rw [Nat.mul_assoc, C.hmul]

/-- The carryless product `clmul accVal env.rVal` fits in `4 * env.L0` limbs of width `env.c`. -/
theorem clmul_lt_prod_pow (C : HornerContract ops w tStep S env) {accVal : ℕ}
    (hacc : accVal < 2 ^ (2 * 3 ^ tStep)) :
    clmul accVal env.rVal < 2 ^ (4 * env.L0 * env.c) := by
  have h4 : 4 * env.L0 * env.c = 2 * (2 * 3 ^ tStep) := by
    calc
      4 * env.L0 * env.c = 2 * (2 * env.L0 * env.c) := by ring
      _ = 2 * (2 * 3 ^ tStep) := by rw [C.two_L0_c]
  rw [h4]
  exact clmul_lt_two_pow_two_mul hacc C.hr_deg

/-- Inner loop cost per iteration. -/
abbrev innerCost (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cReadClmul + 2 * (C.costs.cReadProd + C.costs.cWriteProd)

/-- Outer loop cost per iteration. -/
abbrev outerCost (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cReadAcc + C.innerCost * (2 * env.L0)

/-- Reduce-add loop cost per iteration. -/
abbrev reduceCost (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cReadSeed + 3 * C.costs.cReadProd + C.costs.cWriteAcc

/-- Single Horner step total cost bound. -/
abbrev stepCost (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cZero + C.outerCost * (2 * env.L0) + C.reduceCost * (2 * env.L0)

end

end HornerContract

section FramedEngine

variable {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
variable (C : HornerContract ops w tStep S env)

/-- XOR `lo` and `hi` into adjacent product limbs `im` and `im + 1` in a single framed triple. -/
private theorem writePairProd_ft {s₀ t : Memory.State} {im m curR lo hi : ℕ}
    (ht : C.Inv t) (hfr : t.frontier = s₀.frontier)
    (him : im + 1 < 4 * env.L0) (hlo : lo < 2 ^ env.c) (hhi : hi < 2 ^ env.c)
    (hprod : ∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) :
    Memory.FramedTriple w t (do
      let old0 ← ops.readProd (env, im)
      ops.writeProd ((env, im), old0 ^^^ lo)
      let old1 ← ops.readProd (env, im + 1)
      ops.writeProd ((env, im + 1), old1 ^^^ hi)
      pure (m + 1, curR >>> env.c)) (2 * (C.costs.cReadProd + C.costs.cWriteProd)) S fun r t' =>
        r = (m + 1, curR >>> env.c) ∧ C.Inv t' ∧ t'.frontier = s₀.frontier ∧
        (∀ i < 2 * env.L0, C.accAt t'.mem i = C.accAt t.mem i) ∧
        (∀ d < 4 * env.L0, C.prodAt t'.mem d =
          Function.update
            (Function.update (C.prodAt t.mem) im (C.prodAt t.mem im ^^^ lo))
            (im + 1) (C.prodAt t.mem (im + 1) ^^^ hi) d) ∧
        (∀ d < 4 * env.L0, C.prodAt t'.mem d < 2 ^ env.c) := by
  have hR0 := C.readProd_ft ht (by omega : im < 4 * env.L0)
  have hW0 := C.writeProd_ft ht (by omega : im < 4 * env.L0)
    (Nat.xor_lt_two_pow (hprod im (by omega)) hlo)
  obtain ⟨_, t₁, _, _, hW0_eq, _, ht₁, hfr₁, hacc₁, hprod₁⟩ := hW0.exists_eq
  have hR1 := C.readProd_ft ht₁ (by omega : im + 1 < 4 * env.L0)
  have hprod1_eq : C.prodAt t₁.mem (im + 1) = C.prodAt t.mem (im + 1) := by
    rw [hprod₁ (im + 1) him]
    simp only [show im + 1 ≠ im by omega, ↓reduceIte]
  have hW1 := C.writeProd_ft ht₁ (by omega : im + 1 < 4 * env.L0)
    (val := C.prodAt t₁.mem (im + 1) ^^^ hi)
    (by
      rw [hprod1_eq]
      exact Nat.xor_lt_two_pow (hprod (im + 1) him) hhi)
  obtain ⟨_, t₂, _, _, hW1_eq, _, ht₂, hfr₂, hacc₂, hprod₂⟩ := hW1.exists_eq
  framed_triple
  refine ⟨rfl, ht₂, hfr₂.trans (hfr₁.trans hfr),
    fun i hi_l => (hacc₂ i hi_l).trans (hacc₁ i hi_l), fun d hd => ?_, fun d hd => ?_⟩
  · rw [hprod₂ d hd]
    rcases eq_or_ne d (im + 1) with rfl | hne1
    · simp only [↓reduceIte, hprod1_eq, Function.update_self]
    · simp only [hne1, ↓reduceIte, Function.update_of_ne hne1]
      rw [hprod₁ d hd]
      rcases eq_or_ne d im with rfl | hne0
      · simp only [↓reduceIte, Function.update_self]
      · simp only [hne0, ↓reduceIte, Function.update_of_ne hne0]
  · rw [hprod₂ d hd]
    split_ifs with hd1
    · exact hprod1_eq ▸ Nat.xor_lt_two_pow (hprod (im + 1) him) hhi
    · rw [hprod₁ d hd]
      split_ifs with hd0
      · exact Nat.xor_lt_two_pow (hprod im (by omega)) hlo
      · exact hprod d hd

private theorem innerClmulStepProg_framedTriple {s₀ t : Memory.State}
    {i uLimb m curR P₀ : ℕ}
    (ht : C.Inv t) (hfr : t.frontier = s₀.frontier)
    (hi : i < 2 * env.L0) (hm : m < 2 * env.L0) (hu : uLimb < 2 ^ env.c)
    (hprod : ∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c)
    (hpack : packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
      P₀ ^^^ (clmul uLimb (truncLimbs env.c m env.rVal) <<< (i * env.c)))
    (hcurR : curR = env.rVal >>> (m * env.c)) :
    Memory.FramedTriple w t (innerClmulStepProg ops ((env, (i, uLimb)), (m, curR)))
      C.innerCost S fun r t' =>
        r = (m + 1, env.rVal >>> ((m + 1) * env.c)) ∧ C.Inv t' ∧ t'.frontier = s₀.frontier ∧
        (∀ d < 2 * env.L0, C.accAt t'.mem d = C.accAt t.mem d) ∧
        (∀ d < 4 * env.L0, C.prodAt t'.mem d < 2 ^ env.c) ∧
        packLimbs env.c (4 * env.L0) (C.prodAt t'.mem) =
          P₀ ^^^ (clmul uLimb (truncLimbs env.c (m + 1) env.rVal) <<< (i * env.c)) := by
  let vLimb := curR &&& env.maskC
  have hv_eq : vLimb = getLimb env.c env.rVal m := by
    dsimp only [vLimb]
    rw [hcurR, C.hmc]
    rfl
  have hv_lt : vLimb < 2 ^ env.c :=
    show (curR &&& env.maskC) < 2 ^ env.c from C.hmc ▸ Nat.and_two_pow_sub_one_lt curR env.c
  have hcl := clmul_limb_bounds C.hc_le_b hu hv_lt
  have hRc := C.readClmul_ft ht hu hv_lt
  unfold innerClmulStepProg
  dsimp only
  refine hRc.call_eq (c₂ := 2 * (C.costs.cReadProd + C.costs.cWriteProd)) (Set.empty_subset _) ?_
  have hWp := writePairProd_ft C (im := i + m) (m := m) (curR := curR)
    (lo := clmul uLimb vLimb &&& env.maskC) (hi := clmul uLimb vLimb >>> env.c)
    ht hfr (by omega) (C.hmc ▸ hcl.lo_lt) hcl.hi_lt hprod
  refine hWp.mono le_rfl fun _ t' ⟨hr', ht', hfr', hacc', hprod_fn, hprod_lt⟩ => ?_
  refine ⟨by rw [hr', hcurR, ← Nat.shiftRight_add, ← Nat.succ_mul],
    ht', hfr', hacc', hprod_lt, ?_⟩
  rw [packLimbs_congr hprod_fn, C.hmc, packLimbs_update_pair (C.prodAt t.mem) (by omega)
    hcl.clmul_lt, hpack, Nat.xor_assoc, hv_eq, ← clmul_truncLimbs_right_succ]

/-- Parameterized `Memory.FramedTriple` specification of the `2 * env.L0`-step inner carryless
multiplication loop accumulating `clmul uLimb env.rVal <<< (i * env.c)` into the product limbs. -/
theorem innerClmulLoop_framedTriple {s₀ : Memory.State}
    (safe : ℕ → (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop)
    {i uLimb : ℕ} (hs₀ : C.Inv s₀) (hi : i < 2 * env.L0) (hu : uLimb < 2 ^ env.c)
    (hprod₀ : ∀ d < 4 * env.L0, C.prodAt s₀.mem d < 2 ^ env.c)
    (hsafe : ∀ m < 2 * env.L0, ∀ t, C.Inv t → t.frontier = s₀.frontier →
      (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) →
      safe w ((env, (i, uLimb)), (m, env.rVal >>> (m * env.c))) t) :
    iterationSafe (innerClmulStepProg ops) safe w (env, (i, uLimb)) (2 * env.L0) (0, env.rVal) s₀ ∧
    Memory.FramedTriple w s₀
      (iterate (innerClmulStepProg ops) (env, (i, uLimb)) (2 * env.L0) (0, env.rVal))
      (C.innerCost * (2 * env.L0)) S fun _ t =>
        C.Inv t ∧ t.frontier = s₀.frontier ∧
        (∀ d < 2 * env.L0, C.accAt t.mem d = C.accAt s₀.mem d) ∧
        (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) ∧
        packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
          packLimbs env.c (4 * env.L0) (C.prodAt s₀.mem) ^^^
            (clmul uLimb (truncLimbs env.c (2 * env.L0) env.rVal) <<< (i * env.c)) := by
  refine Memory.FramedTriple.iterate (safe := safe)
    (fun m st t => st = (m, env.rVal >>> (m * env.c)) ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      (∀ d < 2 * env.L0, C.accAt t.mem d = C.accAt s₀.mem d) ∧
      (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) ∧
      packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
        packLimbs env.c (4 * env.L0) (C.prodAt s₀.mem) ^^^
          (clmul uLimb (truncLimbs env.c m env.rVal) <<< (i * env.c)))
    ⟨by simp only [Nat.zero_mul, Nat.shiftRight_zero], hs₀, rfl, fun _ _ => rfl, hprod₀,
      by rw [truncLimbs_zero, clmul_zero_right, Nat.zero_shiftLeft, Nat.xor_zero]⟩
    (fun m hm st t ⟨hst, ht, hfr, hacc, hprod, hpack⟩ _ => by
      subst st
      refine ⟨hsafe m hm t ht hfr hprod, ?_⟩
      refine (innerClmulStepProg_framedTriple C ht hfr hi hm hu hprod hpack rfl).mono
        le_rfl fun r t' ⟨hr', ht', hfr', hacc', hprod', hpack'⟩ =>
        ⟨hr', ht', hfr', fun d hd => (hacc' d hd).trans (hacc d hd), hprod', hpack'⟩)
    (fun _ _ h _ => h.2)

private theorem outerClmulStepProg_framedTriple {s₀ t : Memory.State}
    {accVal i : ℕ}
    (safeIn : ℕ → (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop)
    (ht : C.Inv t) (hfr : t.frontier = s₀.frontier) (hi : i < 2 * env.L0)
    (hacc : ∀ m < 2 * env.L0, C.accAt t.mem m = getLimb env.c accVal m)
    (hprod : ∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c)
    (hpack : packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
      clmul (truncLimbs env.c i accVal) env.rVal)
    (hsafeIn : ∀ m < 2 * env.L0, ∀ t' uLimb, C.Inv t' → t'.frontier = t.frontier →
      uLimb = C.accAt t.mem i → (∀ d < 4 * env.L0, C.prodAt t'.mem d < 2 ^ env.c) →
      safeIn w ((env, (i, uLimb)), (m, env.rVal >>> (m * env.c))) t') :
    Memory.FramedTriple w t (outerClmulStepProg ops (env, i)) C.outerCost S fun r t' =>
      r = i + 1 ∧ C.Inv t' ∧ t'.frontier = s₀.frontier ∧
      (∀ m < 2 * env.L0, C.accAt t'.mem m = getLimb env.c accVal m) ∧
      (∀ d < 4 * env.L0, C.prodAt t'.mem d < 2 ^ env.c) ∧
      packLimbs env.c (4 * env.L0) (C.prodAt t'.mem) =
        clmul (truncLimbs env.c (i + 1) accVal) env.rVal := by
  have hu_eq : C.accAt t.mem i = getLimb env.c accVal i := hacc i hi
  have hu_lt : C.accAt t.mem i < 2 ^ env.c := hu_eq ▸ getLimb_lt env.c accVal i
  have hR := C.readAcc_ft ht hi
  have hIn := (innerClmulLoop_framedTriple C safeIn ht hi hu_lt hprod
    fun m hm t' ht' hfr' hprod' =>
      hsafeIn m hm t' (C.accAt t.mem i) ht' hfr' rfl hprod').2
  obtain ⟨_, t', _, _, hIn_eq, _, ht', hfr', hacc', hprod_lt', hpack'⟩ := hIn.exists_eq
  unfold outerClmulStepProg
  dsimp only
  framed_triple
  refine ⟨rfl, ht', hfr'.trans hfr, fun m hm => (hacc' m hm).trans (hacc m hm), hprod_lt', ?_⟩
  have hr_l : env.rVal < 2 ^ (2 * env.L0 * env.c) := by
    rw [C.two_L0_c]
    exact C.hr_deg
  rw [hpack', hpack, hu_eq, truncLimbs_of_lt hr_l, ← clmul_truncLimbs_left_succ]

/-- Parameterized `Memory.FramedTriple` specification of the `2 * env.L0`-step outer carryless
multiplication loop computing `clmul accVal env.rVal` across the `4 * env.L0` product limbs. -/
theorem outerClmulLoop_framedTriple {s₀ : Memory.State}
    (safeOut : ℕ → HornerEnv × ℕ → Memory.State → Prop) {accVal : ℕ}
    (hs₀ : C.Inv s₀) (hacc_deg : accVal < 2 ^ (2 * 3 ^ tStep))
    (hacc₀ : ∀ m < 2 * env.L0, C.accAt s₀.mem m = getLimb env.c accVal m)
    (hprod₀ : ∀ d < 4 * env.L0, C.prodAt s₀.mem d = 0)
    (hsafeOut : ∀ i < 2 * env.L0, ∀ t, C.Inv t → t.frontier = s₀.frontier →
      (∀ m < 2 * env.L0, C.accAt t.mem m = getLimb env.c accVal m) →
      (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) → safeOut w (env, i) t) :
    iterationSafe (outerClmulStepProg ops) safeOut w env (2 * env.L0) 0 s₀ ∧
    Memory.FramedTriple w s₀ (iterate (outerClmulStepProg ops) env (2 * env.L0) 0)
      (C.outerCost * (2 * env.L0)) S fun _ t =>
        C.Inv t ∧ t.frontier = s₀.frontier ∧
        ∀ d < 4 * env.L0, C.prodAt t.mem d = getLimb env.c (clmul accVal env.rVal) d := by
  have hprod_pack : packLimbs env.c (4 * env.L0) (C.prodAt s₀.mem) = 0 := by
    rw [packLimbs_congr hprod₀, packLimbs_zero_fn]
  have hprod_lt₀ : ∀ d < 4 * env.L0, C.prodAt s₀.mem d < 2 ^ env.c := fun d hd => by
    rw [hprod₀ d hd]
    exact Nat.two_pow_pos _
  refine Memory.FramedTriple.iterate (safe := safeOut)
    (fun i st t => st = i ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      (∀ m < 2 * env.L0, C.accAt t.mem m = getLimb env.c accVal m) ∧
      (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) ∧
      packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
        clmul (truncLimbs env.c i accVal) env.rVal)
    ⟨rfl, hs₀, rfl, hacc₀, hprod_lt₀,
      by rw [hprod_pack, truncLimbs_zero, clmul_zero_left]⟩
    (fun i hi st t ⟨hst, ht, hfr, hacc, hprod, hpack⟩ _ => by
      subst st
      refine ⟨hsafeOut i hi t ht hfr hacc hprod, ?_⟩
      exact (outerClmulStepProg_framedTriple C (fun _ _ _ => True) ht hfr hi hacc hprod
        hpack (fun _ _ _ _ _ _ _ _ => trivial)).mono le_rfl fun _ t' h => h)
    (fun _ t ⟨_, ht, hfr, _, hprod, hpack⟩ _ => ⟨ht, hfr, fun d hd => by
      have hacc_l : accVal < 2 ^ (2 * env.L0 * env.c) := by
        rw [C.two_L0_c]
        exact hacc_deg
      rw [truncLimbs_of_lt hacc_l] at hpack
      rw [← hpack, getLimb_packLimbs_of_lt _ hd (hprod d hd)]⟩)

private theorem reduceAddStepProg_framedTriple {s₀ t : Memory.State}
    {PVal newAcc m : ℕ} (coeffIdx : Fin env.k)
    (ht : C.Inv t) (hfr : t.frontier = s₀.frontier) (hP_lt : PVal < 2 ^ (4 * env.L0 * env.c))
    (hnew : newAcc = reduceTrinomialCode tStep PVal ^^^ (C.θ coeffIdx).val)
    (hprod : ∀ d < 4 * env.L0, C.prodAt t.mem d = getLimb env.c PVal d)
    (hacc : ∀ i < m, C.accAt t.mem i = getLimb env.c newAcc i) (hm : m < 2 * env.L0) :
    Memory.FramedTriple w t (reduceAddStepProg ops ((env, coeffIdx.val), m)) C.reduceCost S
      fun r t' => r = m + 1 ∧ C.Inv t' ∧ t'.frontier = s₀.frontier ∧
        (∀ d < 4 * env.L0, C.prodAt t'.mem d = getLimb env.c PVal d) ∧
        ∀ i < m + 1, C.accAt t'.mem i = getLimb env.c newAcc i := by
  have hRs := C.readSeed_ft coeffIdx ht hm
  have hRp0 := C.readProd_ft ht (by omega : m < 4 * env.L0)
  have hW := C.writeAcc_ft ht hm (getLimb_lt env.c newAcc m)
  obtain ⟨_, t', _, _, hW_eq, _, ht', hfr', hprod', hacc'⟩ := hW.exists_eq
  unfold reduceAddStepProg
  dsimp only [HornerContract.reduceCost]
  by_cases hm_low : m < env.L0
  · have hRp3 := C.readProd_ft ht (by omega : 3 * env.L0 + m < 4 * env.L0)
    have hRp2 := C.readProd_ft ht (by omega : 2 * env.L0 + m < 4 * env.L0)
    have hval : ((C.prodAt t.mem m ^^^ C.prodAt t.mem (3 * env.L0 + m)) ^^^
        C.prodAt t.mem (2 * env.L0 + m)) ^^^ getLimb env.c (C.θ coeffIdx).val m =
        getLimb env.c newAcc m := by
      rw [hprod m (by omega), hprod _ (by omega), hprod _ (by omega), hnew, getLimb_xor,
        getLimb_reduceTrinomialCode_low_of_mul C.hmul hm_low]
    framed_triple [hm_low, pure_bind, hval]
    refine ⟨rfl, ht', hfr'.trans hfr, fun d hd => (hprod' d hd).trans (hprod d hd), fun i hi => ?_⟩
    rw [hacc' i (by omega)]
    split_ifs with him
    · exact him ▸ rfl
    · exact hacc i (by omega)
  · have hRp1 := C.readProd_ft ht (by omega : env.L0 + m < 4 * env.L0)
    have hval : (C.prodAt t.mem m ^^^ C.prodAt t.mem (env.L0 + m)) ^^^
        getLimb env.c (C.θ coeffIdx).val m = getLimb env.c newAcc m := by
      rw [hprod m (by omega), hprod _ (by omega), hnew]
      exact reduceAddStep_high_limb_eq C.hmul hP_lt hm_low hm
    framed_triple [hm_low, pure_bind, hval]
    refine ⟨rfl, ht', hfr'.trans hfr, fun d hd => (hprod' d hd).trans (hprod d hd), fun i hi => ?_⟩
    rw [hacc' i (by omega)]
    split_ifs with him
    · exact him ▸ rfl
    · exact hacc i (by omega)

/-- Parameterized `Memory.FramedTriple` specification of the `2 * env.L0`-step trinomial-reduction
and seed-addition loop writing `reduceTrinomialCode tStep PVal ^^^ (C.θ coeffIdx).val` into the
accumulator limbs. -/
theorem reduceAddLoop_framedTriple {s₀ : Memory.State}
    (safeRed : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    {PVal : ℕ} (coeffIdx : Fin env.k)
    (hs₀ : C.Inv s₀) (hP_lt : PVal < 2 ^ (4 * env.L0 * env.c))
    (hprod₀ : ∀ d < 4 * env.L0, C.prodAt s₀.mem d = getLimb env.c PVal d)
    (hsafeRed : ∀ m < 2 * env.L0, ∀ t, C.Inv t → t.frontier = s₀.frontier →
      (∀ d < 4 * env.L0, C.prodAt t.mem d = getLimb env.c PVal d) →
      safeRed w ((env, coeffIdx.val), m) t) :
    iterationSafe (reduceAddStepProg ops) safeRed w (env, coeffIdx.val) (2 * env.L0) 0 s₀ ∧
    Memory.FramedTriple w s₀
      (iterate (reduceAddStepProg ops) (env, coeffIdx.val) (2 * env.L0) 0)
      (C.reduceCost * (2 * env.L0)) S fun _ t =>
        C.Inv t ∧ t.frontier = s₀.frontier ∧
        ∀ i < 2 * env.L0, C.accAt t.mem i =
          getLimb env.c (reduceTrinomialCode tStep PVal ^^^ (C.θ coeffIdx).val) i := by
  refine Memory.FramedTriple.iterate (safe := safeRed)
    (fun m st t => st = m ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      (∀ d < 4 * env.L0, C.prodAt t.mem d = getLimb env.c PVal d) ∧
      ∀ i < m, C.accAt t.mem i =
        getLimb env.c (reduceTrinomialCode tStep PVal ^^^ (C.θ coeffIdx).val) i)
    ⟨rfl, hs₀, rfl, hprod₀, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    (fun m hm st t ⟨hst, ht, hfr, hprod, hacc⟩ _ => by
      subst st
      refine ⟨hsafeRed m hm t ht hfr hprod, ?_⟩
      exact reduceAddStepProg_framedTriple C coeffIdx ht hfr hP_lt rfl hprod hacc hm)
    (fun _ t ⟨_, ht, hfr, _, hacc⟩ _ => ⟨ht, hfr, hacc⟩)

/-- Parameterized `Memory.FramedTriple` specification of a single `hornerStepProg` step. -/
theorem hornerStepProg_framedTriple {s₀ : Memory.State}
    {accVal j : ℕ} (hs₀ : C.Inv s₀) (hj : j < env.k)
    (hacc_deg : accVal < 2 ^ (2 * 3 ^ tStep))
    (hacc₀ : ∀ m < 2 * env.L0, C.accAt s₀.mem m = getLimb env.c accVal m) :
    Memory.FramedTriple w s₀ (hornerStepProg ops (env, j)) C.stepCost S fun r t =>
      r = j + 1 ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      ∀ m < 2 * env.L0, C.accAt t.mem m =
        getLimb env.c
          (reduceTrinomialCode tStep (clmul accVal env.rVal) ^^^
            (C.θ ⟨env.k - 1 - j, by omega⟩).val) m := by
  obtain ⟨_, s₁, _, _, hZ_eq, _, hs₁, hfr₁, hacc₁, hprod₁⟩ := (C.zeroProd_ft hs₀).exists_eq
  have hacc₁' : ∀ m < 2 * env.L0, C.accAt s₁.mem m = getLimb env.c accVal m :=
    fun m hm => (hacc₁ m hm).trans (hacc₀ m hm)
  obtain ⟨_, s₂, _, _, hOut_eq, _, hs₂, hfr₂, hprod₂⟩ :=
    (outerClmulLoop_framedTriple C (fun _ _ _ => True) hs₁ hacc_deg hacc₁' hprod₁
      fun _ _ _ _ _ _ _ => trivial).2.exists_eq
  obtain ⟨_, s₃, _, _, hRed_eq, _, hs₃, hfr₃, hacc₃⟩ :=
    (reduceAddLoop_framedTriple C (fun _ _ _ => True) ⟨env.k - 1 - j, by omega⟩
      hs₂ (C.clmul_lt_prod_pow hacc_deg) hprod₂ fun _ _ _ _ _ _ => trivial).2.exists_eq
  unfold hornerStepProg hornerStepBodyProg
  dsimp only [HornerContract.stepCost]
  framed_triple

/-- Parameterized `Memory.FramedTriple` specification of the `env.k`-step `hornerStepProg` loop,
proving both `iterationSafe` for any safety predicate preserved along `C.Inv` and exact agreement
with `trinomialPolyEval`. -/
theorem hornerLoopProg_framedTriple {U : ℕ} {s₀ : Memory.State}
    (safe : ℕ → HornerEnv × ℕ → Memory.State → Prop) {z : Fin U} (hz_val : z.val = env.rVal)
    (hs₀ : C.Inv s₀) (hz₀ : ∀ m < 2 * env.L0, C.accAt s₀.mem m = 0)
    (hsafe : ∀ j < env.k, ∀ (t : Memory.State) (accVal : ℕ), C.Inv t →
      t.frontier = s₀.frontier → accVal < 2 ^ (2 * 3 ^ tStep) →
      (∀ m < 2 * env.L0, C.accAt t.mem m = getLimb env.c accVal m) → safe w (env, j) t) :
    iterationSafe (hornerStepProg ops) safe w env env.k 0 s₀ ∧
    Memory.FramedTriple w s₀ (iterate (hornerStepProg ops) env env.k 0) (C.stepCost * env.k) S
      fun _ t => C.Inv t ∧ t.frontier = s₀.frontier ∧
        ∀ m < 2 * env.L0,
          C.accAt t.mem m = getLimb env.c (trinomialPolyEval tStep env.k U C.θ z).val m := by
  let cField : Fin env.k → TrinomialField tStep :=
    fun j => (TrinomialField.equivFin tStep).symm (C.θ j)
  let xField : TrinomialField tStep := AdjoinRoot.mk (trinomial tStep) (polyOfCode z.val)
  refine Memory.FramedTriple.iterate (safe := safe)
    (fun j st t => st = j ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      ∀ m < 2 * env.L0, C.accAt t.mem m = getLimb env.c
        (TrinomialField.equivFin tStep (hornerPrefix tStep env.k cField xField j)).val m)
    ⟨rfl, hs₀, rfl, fun m hm => by
      simpa [hornerPrefix, val_equivFin_zero, getLimb_zero] using hz₀ m hm⟩
    (fun j hj st t ⟨hst, ht, hfr, hacc⟩ _ => by
      subst st
      let acc := hornerPrefix tStep env.k cField xField j
      let accVal := (TrinomialField.equivFin tStep acc).val
      have hacc_deg : accVal < 2 ^ (2 * 3 ^ tStep) := (TrinomialField.equivFin tStep acc).isLt
      refine ⟨hsafe j hj t accVal ht hfr hacc_deg hacc, ?_⟩
      refine (hornerStepProg_framedTriple C ht hj hacc_deg hacc).mono le_rfl
        fun r t' ⟨hr', ht', hfr', hacc'⟩ => ⟨hr', ht', hfr'.trans hfr, fun m hm => ?_⟩
      have hseed : (C.θ ⟨env.k - 1 - j, by omega⟩).val =
          (TrinomialField.equivFin tStep (cField ⟨env.k - 1 - j, by omega⟩)).val :=
        (congrArg Fin.val ((TrinomialField.equivFin tStep).apply_symm_apply _)).symm
      have hmul_val : reduceTrinomialCode tStep (clmul accVal z.val) =
          (TrinomialField.equivFin tStep (acc * xField)).val := by
        rw [TrinomialField.val_equivFin_mul,
          TrinomialField.val_equivFin_mk_polyOfCode tStep (hz_val ▸ C.hr_deg)]
      rw [hacc' m hm, ← hz_val, hmul_val, hseed,
        ← TrinomialField.val_equivFin_add, hornerPrefix_succ_of_lt hj])
    (fun _ t ⟨_, ht, hfr, hacc⟩ _ => ⟨ht, hfr, fun m hm => by
      rw [hacc m hm, hornerPrefix_self_eq_polynomialHash]
      rfl⟩)

end FramedEngine

end Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
