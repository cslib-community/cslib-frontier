/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.ParamsInit
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Parameterized Trinomial-Field Horner Engine

Provides the shared carryless-multiplication, 4-block trinomial-reduction, and Horner-evaluation
step programs (`innerClmulStepProg`, `outerClmulStepProg`, `reduceAddStepProg`, `hornerStepProg`),
pure limb-arithmetic lemmas, `Memory.FramedTriple` contracts (`HornerContract`,
`hornerLoopProg_framedTriple`), and parameterized `Realizes` / `RealizesBounded` composition
certificates over a 13-word environment (`HornerEnv`) and limb-accessor bundle (`HornerOps`).

Also instantiates the shared engine for `RuntimeReducedKWise` (`hornerStepGenProg`,
`HornerStepPre`, `realizesBounded_hornerStepGen`, `hornerLoop_spec`) over plain-word memory and
the word-packed `ReducedKWise` table, for reuse by `TrinomialEvalProg`.

## Main definitions

* `HornerEnv`, `encHornerEnv`, `HornerOps`: 13-word shared environment and limb-accessor bundle.
* `innerClmulStepProg`, `outerClmulStepProg`, `reduceAddStepProg`, `hornerStepProg`: shared Horner
  step programs parameterized by `HornerOps`.
* `HornerContract`, `HornerSafeBridge`: `Memory.FramedTriple` and realization bridge contracts.
* `hornerStepGenProg`, `HornerStepPre`: `RuntimeReducedKWise` backward-compatible Horner step.

## Main results

* `hornerStepProg_framedTriple`, `hornerLoopProg_framedTriple`: parameterized `FramedTriple` Horner
  step and `k`-step loop theorems evaluating `trinomialPolyEval`.
* `realizes_hornerStepProg`, `realizes_hornerLoopProg`, `realizesBounded_hornerStepProg`:
  parameterized `Realizes .exact` and `RealizesBounded .exact` step and loop certificates.
* `realizesBounded_hornerStepGen`, `hornerLoop_spec`: `RuntimeReducedKWise` Horner certificates.

## References

* [BenderFarachColtonKuszmaulKuszmaul2024]
* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Resizable
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.HashFamily.WordRAM Cslib.DataStructure.HashFamily.WordRAM.ReducedKWise
open Cslib.Probability

attribute [local wram_arith] accWords prodWords
  ReducedKWise.seedWords ReducedKWise.tableWords ReducedKWise.space ReducedKWise.tabBase

local notation "rStep" => reducedTrinomialStep
local notation "rChunk" w₀:arg b:arg b':arg => reducedChunkBits (reducedTrinomialStep w₀ b b')
local notation "rHalf" w₀:arg b:arg b':arg => reducedHalfLimbs (reducedTrinomialStep w₀ b b')
local notation "rLimbs" w₀:arg b:arg b':arg => reducedLimbCount (reducedTrinomialStep w₀ b b')
local notation "rPack" w:arg w₀:arg b:arg b':arg =>
  reducedPackShift (reducedTrinomialStep w₀ b b') w

/-! ## Section 1: Pure limb-arithmetic and trinomial-reduction lemmas -/

/-- Packing `n` all-zero `c`-bit limbs produces `0`. -/
theorem packLimbs_zero_fn (c n : ℕ) : packLimbs c n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [packLimbs, ih, Nat.zero_and, Nat.zero_shiftLeft, Nat.xor_zero]

/-- Bounds and `c`-bit limb split of `clmul u v` when `u, v < 2 ^ c` and `c ≤ b`. -/
theorem clmul_limb_bounds {b c u v : ℕ} (hc_le : c ≤ b)
    (hu : u < 2 ^ c) (hv : v < 2 ^ c) :
    (u <<< b) + v < 2 ^ (2 * b) ∧ clmul u v < 2 ^ (2 * c) ∧
      (clmul u v &&& (2 ^ c - 1)) < 2 ^ c ∧ (clmul u v >>> c) < 2 ^ c := by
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
  have h2 : 2 * 3 ^ t = (2 * L₀) * c := by rw [h1]; ring
  have h3 : 3 * 3 ^ t = (3 * L₀) * c := by rw [h1]; ring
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
  have h2 : 2 * 3 ^ t = (2 * L₀) * c := by rw [h1]; ring
  have h3 : 3 * 3 ^ t = (3 * L₀) * c := by rw [h1]; ring
  dsimp only [reduceTrinomialCode]
  rw [h3, h2, h1, getLimb_xor, getLimb_xor, getLimb_xor,
    getLimb_and_low (by omega : L₀ + m < 2 * L₀), getLimb_shiftRight_mul,
    getLimb_and_high c _ (Nat.le_add_right L₀ m), Nat.xor_zero, getLimb_shiftLeft_mul_add,
    getLimb_and_low hm, getLimb_shiftRight_mul, show 3 * L₀ + (L₀ + m) = 4 * L₀ + m by ring]

/-- Any `c`-bit limb at index `d ≥ n` vanishes when `P < 2 ^ (n * c)`. -/
theorem getLimb_eq_zero_of_lt_pow {c d P n : ℕ} (hP : P < 2 ^ (n * c)) (hd : n ≤ d) :
    getLimb c P d = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_getLimb, Nat.zero_testBit]
  have hlt : P < 2 ^ (d * c + k) :=
    hP.trans_le (Nat.pow_le_pow_right two_pos (by have := Nat.mul_le_mul_right c hd; omega))
  rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]

/-- High-half (`L₀ ≤ m < 2 * L₀`) trinomial reduction plus seed limb equals the target limb. -/
theorem reduceAddStep_high_limb_eq {t c L₀ P seed m : ℕ}
    (hmul : L₀ * c = 3 ^ t) (hP : P < 2 ^ (4 * L₀ * c)) (hge : ¬m < L₀) (hm : m < 2 * L₀) :
    (getLimb c P m ^^^ getLimb c P (L₀ + m)) ^^^ getLimb c seed m =
      getLimb c (reduceTrinomialCode t P ^^^ seed) m := by
  have hm' : m - L₀ < L₀ := by omega
  have heq := getLimb_reduceTrinomialCode_high_of_mul (P := P) hmul hm'
  have hz4 : getLimb c P (4 * L₀ + (m - L₀)) = 0 :=
    getLimb_eq_zero_of_lt_pow hP (by omega)
  rw [show L₀ + (m - L₀) = m by omega, hz4, Nat.xor_zero,
    show 2 * L₀ + (m - L₀) = L₀ + m by omega] at heq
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
def innerClmulStepProg (ops : HornerOps) :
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
def outerClmulStepProg (ops : HornerOps) : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, i) => do
    let uLimb ← ops.readAcc (env, i)
    let _ ← iterate (innerClmulStepProg ops) (env, (i, uLimb)) (2 * env.L0) (0, env.rVal)
    pure (i + 1)

/-- Shared 4-block trinomial-reduction and seed-addition step over `ops`. -/
def reduceAddStepProg (ops : HornerOps) : (HornerEnv × ℕ) × ℕ → Memory.Prog ℕ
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
private def hornerStepBodyProg (ops : HornerOps) : HornerEnv × ℕ → Memory.Prog ℕ
  | (env, j) => do
    let _ ← iterate (outerClmulStepProg ops) env (2 * env.L0) 0
    let coeffIdx := env.k - 1 - j
    let _ ← iterate (reduceAddStepProg ops) (env, coeffIdx) (2 * env.L0) 0
    pure (j + 1)

/-- Shared single Horner polynomial evaluation step over `ops`. -/
def hornerStepProg (ops : HornerOps) : HornerEnv × ℕ → Memory.Prog ℕ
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
  hw_pos : 0 < w
  hc_pos : 0 < env.c
  hc_le_b : env.c ≤ env.bShift
  h2b_lt_w : 2 * env.bShift < w
  hmc : env.maskC = 2 ^ env.c - 1
  hL0_pos : 0 < env.L0
  hmul : env.L0 * env.c = 3 ^ tStep
  hr_fit : Fits w env.rVal
  hr_deg : env.rVal < 2 ^ (2 * 3 ^ tStep)
  readAcc_ft : ∀ {t m}, Inv t → m < 2 * env.L0 →
    Memory.FramedTriple w t (ops.readAcc (env, m)) costs.cReadAcc ∅ fun r t' =>
      r = accAt t.mem m ∧ t' = t
  writeAcc_ft : ∀ {t m val}, Inv t → m < 2 * env.L0 → val < 2 ^ env.c →
    Memory.FramedTriple w t (ops.writeAcc ((env, m), val)) costs.cWriteAcc S fun _ t' =>
      Inv t' ∧ t'.frontier = t.frontier ∧ (∀ d < 4 * env.L0, prodAt t'.mem d = prodAt t.mem d) ∧
      ∀ i < 2 * env.L0, accAt t'.mem i = if i = m then val else accAt t.mem i
  readProd_ft : ∀ {t d}, Inv t → d < 4 * env.L0 →
    Memory.FramedTriple w t (ops.readProd (env, d)) costs.cReadProd ∅ fun r t' =>
      r = prodAt t.mem d ∧ t' = t
  writeProd_ft : ∀ {t d val}, Inv t → d < 4 * env.L0 → val < 2 ^ env.c →
    Memory.FramedTriple w t (ops.writeProd ((env, d), val)) costs.cWriteProd S fun _ t' =>
      Inv t' ∧ t'.frontier = t.frontier ∧ (∀ i < 2 * env.L0, accAt t'.mem i = accAt t.mem i) ∧
      ∀ j < 4 * env.L0, prodAt t'.mem j = if j = d then val else prodAt t.mem j
  readClmul_ft : ∀ {t u v}, Inv t → u < 2 ^ env.c → v < 2 ^ env.c →
    Memory.FramedTriple w t (ops.readClmul (env, (u <<< env.bShift) + v)) costs.cReadClmul ∅
      fun r t' => r = clmul u v ∧ t' = t
  readSeed_ft : ∀ {t} (coeffIdx : Fin env.k) {m}, Inv t → m < 2 * env.L0 →
    Memory.FramedTriple w t (ops.readSeedLimb ((env, coeffIdx.val), m)) costs.cReadSeed ∅
      fun r t' => r = getLimb env.c (θ coeffIdx).val m ∧ t' = t
  zeroProd_ft : ∀ {t}, Inv t →
    Memory.FramedTriple w t (ops.zeroProd env) costs.cZero S fun _ t' =>
      Inv t' ∧ t'.frontier = t.frontier ∧ (∀ i < 2 * env.L0, accAt t'.mem i = accAt t.mem i) ∧
      ∀ d < 4 * env.L0, prodAt t'.mem d = 0

namespace HornerContract

theorem hc_lt_w {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env) : env.c < w := by
  have := C.hc_pos; have := C.hc_le_b; have := C.h2b_lt_w; omega

theorem two_L0_c {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env) : 2 * env.L0 * env.c = 2 * 3 ^ tStep := by
  rw [Nat.mul_assoc, C.hmul]

/-- Inner loop cost per iteration. -/
abbrev innerCost {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cReadClmul + 2 * (C.costs.cReadProd + C.costs.cWriteProd)

/-- Outer loop cost per iteration. -/
abbrev outerCost {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cReadAcc + C.innerCost * (2 * env.L0)

/-- Reduce-add loop cost per iteration. -/
abbrev reduceCost {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cReadSeed + 3 * C.costs.cReadProd + C.costs.cWriteAcc

/-- Single Horner step total cost bound. -/
abbrev stepCost {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env) : ℕ :=
  C.costs.cZero + C.outerCost * (2 * env.L0) + C.reduceCost * (2 * env.L0)

end HornerContract

private theorem writePairProd_ft {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ} {env : HornerEnv}
    (C : HornerContract ops w tStep S env) {s₀ t : Memory.State} {im m curR lo hi : ℕ}
    (ht : C.Inv t) (hfr : t.frontier = s₀.frontier)
    (him : im + 1 < 4 * env.L0) (hlo : lo < 2 ^ env.c) (hhi : hi < 2 ^ env.c)
    (hprod : ∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) :
    let f := C.prodAt t.mem
    Memory.FramedTriple w t (do
      let old0 ← ops.readProd (env, im)
      ops.writeProd ((env, im), old0 ^^^ lo)
      let old1 ← ops.readProd (env, im + 1)
      ops.writeProd ((env, im + 1), old1 ^^^ hi)
      pure (m + 1, curR >>> env.c)) (2 * (C.costs.cReadProd + C.costs.cWriteProd)) S fun r t' =>
        r = (m + 1, curR >>> env.c) ∧ C.Inv t' ∧ t'.frontier = s₀.frontier ∧
        (∀ i < 2 * env.L0, C.accAt t'.mem i = C.accAt t.mem i) ∧
        (∀ d < 4 * env.L0, C.prodAt t'.mem d =
          Function.update (Function.update f im (f im ^^^ lo)) (im + 1) (f (im + 1) ^^^ hi) d) ∧
        (∀ d < 4 * env.L0, C.prodAt t'.mem d < 2 ^ env.c) := by
  intro f
  have hR0 := C.readProd_ft ht (by omega : im < 4 * env.L0)
  rw [show 2 * (C.costs.cReadProd + C.costs.cWriteProd) =
    C.costs.cReadProd + (C.costs.cWriteProd + (C.costs.cReadProd + C.costs.cWriteProd)) by ring]
  refine hR0.call_eq (c₂ := C.costs.cWriteProd + (C.costs.cReadProd + C.costs.cWriteProd))
    (Set.empty_subset _) ?_
  have hW0 := C.writeProd_ft ht (by omega : im < 4 * env.L0)
    (Nat.xor_lt_two_pow (hprod im (by omega)) hlo)
  refine hW0.call (c₂ := C.costs.cReadProd + C.costs.cWriteProd) subset_rfl
    (fun _ t₁ ⟨ht₁, hfr₁, hacc₁, hprod₁⟩ _ => ?_)
  have hR1 := C.readProd_ft ht₁ (by omega : im + 1 < 4 * env.L0)
  refine hR1.call_eq (c₂ := C.costs.cWriteProd) (Set.empty_subset _) ?_
  have hprod1_eq : C.prodAt t₁.mem (im + 1) = f (im + 1) := by
    rw [hprod₁ (im + 1) him]
    simp only [show im + 1 ≠ im by omega, ↓reduceIte]
    rfl
  have hW1 := C.writeProd_ft ht₁ (by omega : im + 1 < 4 * env.L0)
    (val := C.prodAt t₁.mem (im + 1) ^^^ hi)
    (by rw [hprod1_eq]; exact Nat.xor_lt_two_pow (hprod (im + 1) him) hhi)
  refine hW1.call (c₂ := 0) subset_rfl (fun _ t₂ ⟨ht₂, hfr₂, hacc₂, hprod₂⟩ _ => ?_)
  refine Memory.FramedTriple.pure ⟨rfl, ht₂, hfr₂.trans (hfr₁.trans hfr),
    fun i hi_l => (hacc₂ i hi_l).trans (hacc₁ i hi_l), fun d hd => ?_, fun d hd => ?_⟩
  · rw [hprod₂ d hd]
    rcases eq_or_ne d (im + 1) with rfl | hne1
    · simp only [↓reduceIte, hprod1_eq, Function.update_self]
    · simp only [hne1, ↓reduceIte, Function.update_of_ne hne1]
      rw [hprod₁ d hd]
      rcases eq_or_ne d im with rfl | hne0
      · simp only [↓reduceIte, Function.update_self]; dsimp only [f]
      · simp only [hne0, ↓reduceIte, Function.update_of_ne hne0]; dsimp only [f]
  · rw [hprod₂ d hd]
    split_ifs with hd1
    · exact hprod1_eq ▸ Nat.xor_lt_two_pow (hprod (im + 1) him) hhi
    · rw [hprod₁ d hd]
      split_ifs with hd0
      · exact Nat.xor_lt_two_pow (hprod im (by omega)) hlo
      · exact hprod d hd

private theorem innerClmulStepProg_framedTriple {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ t : Memory.State}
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
    dsimp only [vLimb]; rw [hcurR, C.hmc]; rfl
  have hv_lt : vLimb < 2 ^ env.c :=
    show (curR &&& env.maskC) < 2 ^ env.c from C.hmc ▸ Nat.and_two_pow_sub_one_lt curR env.c
  obtain ⟨_, hcl_lt, hlo_lt, hhi_lt⟩ := clmul_limb_bounds C.hc_le_b hu hv_lt
  have hRc := C.readClmul_ft ht hu hv_lt
  unfold innerClmulStepProg
  dsimp only
  refine hRc.call_eq (c₂ := 2 * (C.costs.cReadProd + C.costs.cWriteProd)) (Set.empty_subset _) ?_
  have hWp := writePairProd_ft C (im := i + m) (m := m) (curR := curR)
    (lo := clmul uLimb vLimb &&& env.maskC) (hi := clmul uLimb vLimb >>> env.c)
    ht hfr (by omega) (C.hmc ▸ hlo_lt) hhi_lt hprod
  exact hWp.mono le_rfl fun _ t' ⟨hr', ht', hfr', hacc', hprod_fn, hprod_lt⟩ =>
    ⟨by rw [hr', hcurR, ← Nat.shiftRight_add, ← Nat.succ_mul],
      ht', hfr', hacc', hprod_lt,
      by
        rw [packLimbs_congr hprod_fn, C.hmc, packLimbs_update_pair (C.prodAt t.mem) (by omega)
          hcl_lt, hpack, Nat.xor_assoc, hv_eq, ← clmul_truncLimbs_right_succ]⟩

private theorem innerClmulLoop_framedTriple {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ : Memory.State}
    (safe : ℕ → (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop)
    {i uLimb : ℕ} (hs₀ : C.Inv s₀) (hi : i < 2 * env.L0) (hu : uLimb < 2 ^ env.c)
    (hprod₀ : ∀ d < 4 * env.L0, C.prodAt s₀.mem d < 2 ^ env.c)
    (hsafe : ∀ m < 2 * env.L0, ∀ t, C.Inv t → t.frontier = s₀.frontier →
      (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) →
      safe w ((env, (i, uLimb)), (m, env.rVal >>> (m * env.c))) t) :
    let P₀ := packLimbs env.c (4 * env.L0) (C.prodAt s₀.mem)
    iterationSafe (innerClmulStepProg ops) safe w (env, (i, uLimb)) (2 * env.L0) (0, env.rVal) s₀ ∧
    Memory.FramedTriple w s₀
      (iterate (innerClmulStepProg ops) (env, (i, uLimb)) (2 * env.L0) (0, env.rVal))
      (C.innerCost * (2 * env.L0)) S fun _ t =>
        C.Inv t ∧ t.frontier = s₀.frontier ∧
        (∀ d < 2 * env.L0, C.accAt t.mem d = C.accAt s₀.mem d) ∧
        (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) ∧
        packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
          P₀ ^^^ (clmul uLimb (truncLimbs env.c (2 * env.L0) env.rVal) <<< (i * env.c)) := by
  intro P₀
  refine Memory.FramedTriple.iterate (safe := safe)
    (fun m st t => st = (m, env.rVal >>> (m * env.c)) ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      (∀ d < 2 * env.L0, C.accAt t.mem d = C.accAt s₀.mem d) ∧
      (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) ∧
      packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
        P₀ ^^^ (clmul uLimb (truncLimbs env.c m env.rVal) <<< (i * env.c)))
    ⟨by simp only [Nat.zero_mul, Nat.shiftRight_zero], hs₀, rfl, fun _ _ => rfl, hprod₀,
      by rw [truncLimbs_zero, clmul_zero_right, Nat.zero_shiftLeft, Nat.xor_zero]⟩
    (fun m hm st t ⟨hst, ht, hfr, hacc, hprod, hpack⟩ _ => by
      subst st
      refine ⟨hsafe m hm t ht hfr hprod, ?_⟩
      refine (innerClmulStepProg_framedTriple C ht hfr hi hm hu hprod hpack rfl).mono
        le_rfl fun r t' ⟨hr', ht', hfr', hacc', hprod', hpack'⟩ =>
        ⟨hr', ht', hfr', fun d hd => (hacc' d hd).trans (hacc d hd), hprod', hpack'⟩)
    (fun _ _ h _ => h.2)

private theorem outerClmulStepProg_framedTriple {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ t : Memory.State}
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
  unfold outerClmulStepProg
  dsimp only
  refine hR.call_eq (c₂ := C.innerCost * (2 * env.L0)) (Set.empty_subset _) ?_
  have hIn := (innerClmulLoop_framedTriple C safeIn ht hi hu_lt hprod
    fun m hm t' ht' hfr' hprod' =>
      hsafeIn m hm t' (C.accAt t.mem i) ht' hfr' rfl hprod').2
  refine hIn.call (c₂ := 0) subset_rfl fun _ t' ⟨ht', hfr', hacc', hprod_lt', hpack'⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨rfl, ht', hfr'.trans hfr,
    fun m hm => (hacc' m hm).trans (hacc m hm), hprod_lt', ?_⟩
  have hr_l : env.rVal < 2 ^ (2 * env.L0 * env.c) := by rw [C.two_L0_c]; exact C.hr_deg
  rw [hpack', hpack, hu_eq, truncLimbs_of_lt hr_l, ← clmul_truncLimbs_left_succ]

private theorem outerClmulLoop_framedTriple {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ : Memory.State}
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
  refine Memory.FramedTriple.iterate (safe := safeOut)
    (fun i st t => st = i ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      (∀ m < 2 * env.L0, C.accAt t.mem m = getLimb env.c accVal m) ∧
      (∀ d < 4 * env.L0, C.prodAt t.mem d < 2 ^ env.c) ∧
      packLimbs env.c (4 * env.L0) (C.prodAt t.mem) =
        clmul (truncLimbs env.c i accVal) env.rVal)
    ⟨rfl, hs₀, rfl, hacc₀, fun d hd => by rw [hprod₀ d hd]; exact Nat.two_pow_pos _,
      by rw [hprod_pack, truncLimbs_zero, clmul_zero_left]⟩
    (fun i hi st t ⟨hst, ht, hfr, hacc, hprod, hpack⟩ _ => by
      subst st
      refine ⟨hsafeOut i hi t ht hfr hacc hprod, ?_⟩
      exact (outerClmulStepProg_framedTriple C (fun _ _ _ => True) ht hfr hi hacc hprod
        hpack (fun _ _ _ _ _ _ _ _ => trivial)).mono le_rfl fun _ t' h => h)
    (fun _ t ⟨_, ht, hfr, _, hprod, hpack⟩ _ => ⟨ht, hfr, fun d hd => by
      have hacc_l : accVal < 2 ^ (2 * env.L0 * env.c) := by rw [C.two_L0_c]; exact hacc_deg
      rw [truncLimbs_of_lt hacc_l] at hpack
      rw [← hpack, getLimb_packLimbs_of_lt _ hd (hprod d hd)]⟩)

private theorem reduceAddStepProg_write_ft {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ t : Memory.State}
    {m val PVal newAcc : ℕ} (ht : C.Inv t) (hfr : t.frontier = s₀.frontier) (hm : m < 2 * env.L0)
    (hprod : ∀ d < 4 * env.L0, C.prodAt t.mem d = getLimb env.c PVal d)
    (hacc : ∀ i < m, C.accAt t.mem i = getLimb env.c newAcc i)
    (hval : val = getLimb env.c newAcc m) :
    Memory.FramedTriple w t (do ops.writeAcc ((env, m), val); pure (m + 1))
      C.costs.cWriteAcc S fun r t' =>
        r = m + 1 ∧ C.Inv t' ∧ t'.frontier = s₀.frontier ∧
        (∀ d < 4 * env.L0, C.prodAt t'.mem d = getLimb env.c PVal d) ∧
        ∀ i < m + 1, C.accAt t'.mem i = getLimb env.c newAcc i := by
  have hW := C.writeAcc_ft ht hm (hval ▸ getLimb_lt env.c newAcc m)
  refine hW.call (c₂ := 0) subset_rfl fun _ t' ⟨ht', hfr', hprod', hacc'⟩ _ => ?_
  refine Memory.FramedTriple.pure ⟨rfl, ht', hfr'.trans hfr,
    fun d hd => (hprod' d hd).trans (hprod d hd), fun i hi => ?_⟩
  rw [hacc' i (by omega)]
  split_ifs with him
  · exact him ▸ hval
  · exact hacc i (by omega)

private theorem reduceAddStepProg_framedTriple {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ t : Memory.State}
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
  unfold reduceAddStepProg
  dsimp only
  rw [show C.reduceCost =
    C.costs.cReadSeed + (C.costs.cReadProd + (2 * C.costs.cReadProd + C.costs.cWriteAcc)) by
    dsimp only [HornerContract.reduceCost]; ring]
  refine hRs.call_eq (c₂ := C.costs.cReadProd + (2 * C.costs.cReadProd + C.costs.cWriteAcc))
    (Set.empty_subset _) ?_
  refine hRp0.call_eq (c₂ := 2 * C.costs.cReadProd + C.costs.cWriteAcc) (Set.empty_subset _) ?_
  split_ifs with hm_low
  · have hRp3 := C.readProd_ft ht (by omega : 3 * env.L0 + m < 4 * env.L0)
    have hRp2 := C.readProd_ft ht (by omega : 2 * env.L0 + m < 4 * env.L0)
    rw [show 2 * C.costs.cReadProd + C.costs.cWriteAcc =
      C.costs.cReadProd + (C.costs.cReadProd + C.costs.cWriteAcc) by ring]
    refine hRp3.call_eq (c₂ := C.costs.cReadProd + C.costs.cWriteAcc) (Set.empty_subset _)
      (hRp2.call_eq (c₂ := C.costs.cWriteAcc) (Set.empty_subset _)
        (reduceAddStepProg_write_ft C ht hfr hm hprod hacc ?_))
    rw [hprod m (by omega), hprod _ (by omega), hprod _ (by omega), hnew, getLimb_xor,
      getLimb_reduceTrinomialCode_low_of_mul C.hmul hm_low]
  · have hRp1 := C.readProd_ft ht (by omega : env.L0 + m < 4 * env.L0)
    refine (hRp1.call_eq (c₂ := C.costs.cWriteAcc) (Set.empty_subset _)
      (reduceAddStepProg_write_ft C ht hfr hm hprod hacc ?_)).mono (by omega) fun _ _ h => h
    rw [hprod m (by omega), hprod _ (by omega), hnew]
    exact reduceAddStep_high_limb_eq C.hmul hP_lt hm_low hm

private theorem reduceAddLoop_framedTriple {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ : Memory.State}
    (safeRed : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    {PVal : ℕ} (coeffIdx : Fin env.k)
    (hs₀ : C.Inv s₀) (hP_lt : PVal < 2 ^ (4 * env.L0 * env.c))
    (hprod₀ : ∀ d < 4 * env.L0, C.prodAt s₀.mem d = getLimb env.c PVal d)
    (hsafeRed : ∀ m < 2 * env.L0, ∀ t, C.Inv t → t.frontier = s₀.frontier →
      (∀ d < 4 * env.L0, C.prodAt t.mem d = getLimb env.c PVal d) →
      safeRed w ((env, coeffIdx.val), m) t) :
    let newAcc := reduceTrinomialCode tStep PVal ^^^ (C.θ coeffIdx).val
    iterationSafe (reduceAddStepProg ops) safeRed w (env, coeffIdx.val) (2 * env.L0) 0 s₀ ∧
    Memory.FramedTriple w s₀
      (iterate (reduceAddStepProg ops) (env, coeffIdx.val) (2 * env.L0) 0)
      (C.reduceCost * (2 * env.L0)) S fun _ t =>
        C.Inv t ∧ t.frontier = s₀.frontier ∧
        ∀ i < 2 * env.L0, C.accAt t.mem i = getLimb env.c newAcc i := by
  intro newAcc
  refine Memory.FramedTriple.iterate (safe := safeRed)
    (fun m st t => st = m ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      (∀ d < 4 * env.L0, C.prodAt t.mem d = getLimb env.c PVal d) ∧
      ∀ i < m, C.accAt t.mem i = getLimb env.c newAcc i)
    ⟨rfl, hs₀, rfl, hprod₀, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    (fun m hm st t ⟨hst, ht, hfr, hprod, hacc⟩ _ => by
      subst st
      refine ⟨hsafeRed m hm t ht hfr hprod, ?_⟩
      exact reduceAddStepProg_framedTriple C coeffIdx ht hfr hP_lt rfl hprod hacc hm)
    (fun _ t ⟨_, ht, hfr, _, hacc⟩ _ => ⟨ht, hfr, hacc⟩)

/-- Parameterized `Memory.FramedTriple` specification of a single `hornerStepProg` step. -/
theorem hornerStepProg_framedTriple {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ : Memory.State}
    {accVal j : ℕ} (hs₀ : C.Inv s₀) (hj : j < env.k)
    (hacc_deg : accVal < 2 ^ (2 * 3 ^ tStep))
    (hacc₀ : ∀ m < 2 * env.L0, C.accAt s₀.mem m = getLimb env.c accVal m) :
    let coeffIdx : Fin env.k := ⟨env.k - 1 - j, by omega⟩
    let newAcc := reduceTrinomialCode tStep (clmul accVal env.rVal) ^^^ (C.θ coeffIdx).val
    Memory.FramedTriple w s₀ (hornerStepProg ops (env, j)) C.stepCost S fun r t =>
      r = j + 1 ∧ C.Inv t ∧ t.frontier = s₀.frontier ∧
      ∀ m < 2 * env.L0, C.accAt t.mem m = getLimb env.c newAcc m := by
  intro coeffIdx newAcc
  have hZ := C.zeroProd_ft hs₀
  unfold hornerStepProg hornerStepBodyProg
  dsimp only
  rw [show C.stepCost =
    C.costs.cZero + (C.outerCost * (2 * env.L0) + C.reduceCost * (2 * env.L0)) by
    dsimp only [HornerContract.stepCost]; ring]
  refine hZ.call (c₂ := C.outerCost * (2 * env.L0) + C.reduceCost * (2 * env.L0)) subset_rfl
    fun _ s₁ ⟨hs₁, hfr₁, hacc₁, hprod₁⟩ _ => ?_
  have hacc₁' : ∀ m < 2 * env.L0, C.accAt s₁.mem m = getLimb env.c accVal m :=
    fun m hm => (hacc₁ m hm).trans (hacc₀ m hm)
  have hOut := (outerClmulLoop_framedTriple C (fun _ _ _ => True) hs₁ hacc_deg hacc₁' hprod₁
    fun _ _ _ _ _ _ _ => trivial).2
  refine hOut.call (c₂ := C.reduceCost * (2 * env.L0)) subset_rfl
    fun _ s₂ ⟨hs₂, hfr₂, hprod₂⟩ _ => ?_
  have hP_lt : clmul accVal env.rVal < 2 ^ (4 * env.L0 * env.c) := by
    rw [show 4 * env.L0 * env.c = 2 * (2 * env.L0 * env.c) by ring, C.two_L0_c]
    exact clmul_lt_two_pow_two_mul hacc_deg C.hr_deg
  have hRed := (reduceAddLoop_framedTriple C (fun _ _ _ => True) coeffIdx hs₂ hP_lt hprod₂
    fun _ _ _ _ _ _ => trivial).2
  refine hRed.call (c₂ := 0) subset_rfl fun _ s₃ ⟨hs₃, hfr₃, hacc₃⟩ _ => ?_
  exact Memory.FramedTriple.pure ⟨rfl, hs₃, hfr₃.trans (hfr₂.trans hfr₁), hacc₃⟩

/-- Parameterized `Memory.FramedTriple` specification of the `env.k`-step `hornerStepProg` loop,
proving both `iterationSafe` for any safety predicate preserved along `C.Inv` and exact agreement
with `trinomialPolyEval`. -/
theorem hornerLoopProg_framedTriple {ops : HornerOps} {w tStep U : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env) {s₀ : Memory.State}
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
      rw [hacc' m hm, ← hz_val, show reduceTrinomialCode tStep (clmul accVal z.val) =
          (TrinomialField.equivFin tStep (acc * xField)).val by
        rw [TrinomialField.val_equivFin_mul,
          TrinomialField.val_equivFin_mk_polyOfCode tStep (hz_val ▸ C.hr_deg)],
        hseed, ← TrinomialField.val_equivFin_add, hornerPrefix_succ_of_lt hj])
    (fun _ t ⟨_, ht, hfr, hacc⟩ _ => ⟨ht, hfr, fun m hm => by
      rw [hacc m hm, hornerPrefix_self_eq_polynomialHash]; rfl⟩)

/-! ## Section 4: Shared `Realizes` and `RealizesBounded` composition engine -/

/-- Client safety-domain bridge tying `HornerContract.Inv` to primitive realization preconditions
at word width `w` and environment `env`. -/
structure HornerSafeBridge (ops : HornerOps) (w tStep : ℕ) (S : Set ℕ) (env : HornerEnv)
    (C : HornerContract ops w tStep S env)
    (sra : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swa : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (srp : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swp : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (src : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (srs : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (sz : ℕ → HornerEnv → Memory.State → Prop) : Prop where
  hfit4 : Fits w (4 * env.L0)
  hfitK : Fits w env.k
  ra : ∀ t m, C.Inv t → m < 2 * env.L0 → sra w (env, m) t
  wa : ∀ t m v, C.Inv t → m < 2 * env.L0 → v < 2 ^ env.c → swa w ((env, m), v) t
  rp : ∀ t d, C.Inv t → d < 4 * env.L0 → srp w (env, d) t
  wp : ∀ t d v, C.Inv t → d < 4 * env.L0 → v < 2 ^ env.c → swp w ((env, d), v) t
  rc : ∀ t u v, C.Inv t → u < 2 ^ env.c → v < 2 ^ env.c → src w (env, (u <<< env.bShift) + v) t
  rs : ∀ t coeffIdx m, C.Inv t → coeffIdx < env.k → m < 2 * env.L0 →
    srs w ((env, coeffIdx), m) t
  zp : ∀ t, C.Inv t → sz w env t

/-- Shared realization precondition for `innerClmulStepProg`. -/
def SharedInnerPre (ops : HornerOps)
    (sra : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swa : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (srp : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swp : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (src : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (srs : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (sz : ℕ → HornerEnv → Memory.State → Prop)
    (w : ℕ) : (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((env, (i, uLimb)), (m, curR)), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz ∧
      C.Inv s ∧ i < 2 * env.L0 ∧ m < 2 * env.L0 ∧ uLimb < 2 ^ env.c ∧ Fits w curR ∧
      ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c

/-- Shared realization precondition for `outerClmulStepProg`. -/
def SharedOuterPre (ops : HornerOps)
    (sra : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swa : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (srp : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swp : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (src : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (srs : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (sz : ℕ → HornerEnv → Memory.State → Prop)
    (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, i), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz ∧
      C.Inv s ∧ i < 2 * env.L0 ∧ (∀ m < 2 * env.L0, C.accAt s.mem m < 2 ^ env.c) ∧
      ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c

/-- Shared realization precondition for `reduceAddStepProg`. -/
def SharedReduceAddPre (ops : HornerOps)
    (sra : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swa : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (srp : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swp : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (src : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (srs : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (sz : ℕ → HornerEnv → Memory.State → Prop)
    (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, coeffIdx), m), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz ∧
      C.Inv s ∧ coeffIdx < env.k ∧ m < 2 * env.L0 ∧
      ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c

/-- Shared realization precondition for `hornerStepProg`. -/
@[expose] def SharedHornerPre (ops : HornerOps)
    (sra : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swa : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (srp : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (swp : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (src : ℕ → HornerEnv × ℕ → Memory.State → Prop)
    (srs : ℕ → (HornerEnv × ℕ) × ℕ → Memory.State → Prop)
    (sz : ℕ → HornerEnv → Memory.State → Prop)
    (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, j), s =>
    ∃ tStep S, ∃ C : HornerContract ops w tStep S env,
      HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz ∧
      ∃ accVal < 2 ^ (2 * 3 ^ tStep), C.Inv s ∧ j < env.k ∧
        ∀ m < 2 * env.L0, C.accAt s.mem m = getLimb env.c accVal m

private theorem sharedInnerStep_aux {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env)
    {sra swa srp swp src srs sz}
    (B : HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz)
    {i uLimb m curR : ℕ} {s : Memory.State} (hs : C.Inv s)
    (hi : i < 2 * env.L0) (hm : m < 2 * env.L0) (hu : uLimb < 2 ^ env.c) (hcur : Fits w curR)
    (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    let vLimb := curR &&& env.maskC
    let idx := (uLimb <<< env.bShift) + vLimb
    let s₁ := (Memory.spec 0).clientState s (ops.readClmul (env, idx))
    let cl := (Memory.spec 0).clientResult s (ops.readClmul (env, idx))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, i + m))
    let old0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, i + m))
    let s₃ := (Memory.spec 0).clientState s₂
      (ops.writeProd ((env, i + m), old0 ^^^ (cl &&& env.maskC)))
    let s₄ := (Memory.spec 0).clientState s₃ (ops.readProd (env, i + m + 1))
    let old1 := (Memory.spec 0).clientResult s₃ (ops.readProd (env, i + m + 1))
    Fits w (2 ^ (2 * env.bShift)) ∧ Fits w (2 ^ env.c) ∧ Fits w idx ∧ Fits w (curR >>> env.c) ∧
    src w (env, idx) s ∧ srp w (env, i + m) s₁ ∧
    Fits w (old0 ^^^ (cl &&& env.maskC)) ∧
    swp w ((env, i + m), old0 ^^^ (cl &&& env.maskC)) s₂ ∧
    srp w (env, i + m + 1) s₃ ∧ Fits w (old1 ^^^ (cl >>> env.c)) ∧
    swp w ((env, i + m + 1), old1 ^^^ (cl >>> env.c)) s₄ := by
  dsimp only
  have hpow2b : Fits w (2 ^ (2 * env.bShift)) := Nat.pow_lt_pow_right Nat.one_lt_two C.h2b_lt_w
  have hpowc : Fits w (2 ^ env.c) := Nat.pow_lt_pow_right Nat.one_lt_two C.hc_lt_w
  have hv_lt : (curR &&& env.maskC) < 2 ^ env.c := C.hmc ▸ Nat.and_two_pow_sub_one_lt _ _
  obtain ⟨hidx_b, _, hlo_lt, hhi_lt⟩ := clmul_limb_bounds C.hc_le_b hu hv_lt
  obtain ⟨_, _, _, hcl_eq, hs1_eq⟩ := framedTriple_iff_realization.mp (C.readClmul_ft hs hu hv_lt)
  obtain ⟨_, _, _, hold0_eq, hs2_eq⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : i + m < 4 * env.L0))
  have hx0_lt : ((Memory.spec 0).clientResult s (ops.readProd (env, i + m)) ^^^
      (clmul uLimb (curR &&& env.maskC) &&& env.maskC)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow (hold0_eq ▸ hprod (i + m) (by omega)) (C.hmc ▸ hlo_lt)
  let sWp := (Memory.spec 0).clientState s
    (ops.writeProd ((env, i + m), (Memory.spec 0).clientResult s (ops.readProd (env, i + m)) ^^^
      (clmul uLimb (curR &&& env.maskC) &&& env.maskC)))
  obtain ⟨_, _, _, hs_wp, _, _, hprod3⟩ := framedTriple_iff_realization.mp
    (C.writeProd_ft hs (by omega : i + m < 4 * env.L0) hx0_lt)
  obtain ⟨_, _, _, hold1_eq, hs4_eq⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs_wp (by omega : i + m + 1 < 4 * env.L0))
  have hx1_lt : ((Memory.spec 0).clientResult sWp (ops.readProd (env, i + m + 1)) ^^^
      (clmul uLimb (curR &&& env.maskC) >>> env.c)) < 2 ^ env.c := by
    rw [hold1_eq, hprod3 (i + m + 1) (by omega)]
    simp only [show i + m + 1 ≠ i + m by omega, ↓reduceIte]
    exact Nat.xor_lt_two_pow (hprod (i + m + 1) (by omega)) hhi_lt
  refine ⟨hpow2b, hpowc, hidx_b.trans hpow2b, hcur.of_le (Nat.shiftRight_le _ _),
    B.rc s uLimb _ hs hu hv_lt, hs1_eq.symm ▸ B.rp s (i + m) hs (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1_eq, hcl_eq]; exact hx0_lt.trans hpowc
  · rw [hs1_eq, hs2_eq, hcl_eq]; exact B.wp s (i + m) _ hs (by omega) hx0_lt
  · rw [hs1_eq, hs2_eq, hcl_eq]; exact B.rp _ (i + m + 1) hs_wp (by omega)
  · rw [hs1_eq, hs2_eq, hcl_eq]; exact hx1_lt.trans hpowc
  · rw [hs1_eq, hs2_eq, hcl_eq, hs4_eq]
    exact B.wp _ (i + m + 1) _ hs_wp (by omega) hx1_lt

/-- Parameterized `Realizes .exact` certificate for `innerClmulStepProg`. -/
theorem realizes_innerClmulStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      src (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swp (fun _ _ => 0)) :
    Realizes .exact (innerClmulStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (SharedInnerPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  realize [hrc, hrp, hwp]
  all_goals (
    rcases d with ⟨⟨env, ⟨i, uLimb⟩⟩, ⟨m, curR⟩⟩
    obtain ⟨tStep, S, C, B, hs, hi, hm, hu, hcur, hprod⟩ := h
    dsimp only at *
    have haux := sharedInnerStep_aux C B hs hi hm hu hcur hprod
    have hpowc := haux.2.1; have hfit4 := B.hfit4)
  all_goals first
    | exact haux.2.2.1 | exact haux.2.2.2.2.1
    | exact hfit4.of_le (by omega)
    | exact haux.2.2.2.2.2.1 | exact haux.2.2.2.2.2.2.1 | exact haux.2.2.2.2.2.2.2.1
    | exact haux.2.2.2.2.2.2.2.2.1 | exact haux.2.2.2.2.2.2.2.2.2.1
    | exact haux.2.2.2.2.2.2.2.2.2.2

/-- Parameterized `RealizesBounded .exact` certificate for `innerClmulStepProg`. -/
theorem realizesBounded_innerClmulStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hrc : RealizesBounded .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      src (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwp : RealizesBounded .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swp (fun _ _ => 0)) :
    RealizesBounded .exact (innerClmulStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (SharedInnerPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  realize [hrc, hrp, hwp]
  all_goals (
    rcases d with ⟨⟨env, ⟨i, uLimb⟩⟩, ⟨m, curR⟩⟩
    obtain ⟨tStep, S, C, B, hs, hi, hm, hu, hcur, hprod⟩ := h
    dsimp only at *
    have haux := sharedInnerStep_aux C B hs hi hm hu hcur hprod
    have hpowc := haux.2.1; have hfit4 := B.hfit4)
  all_goals first
    | exact haux.2.2.1 | exact haux.2.2.2.2.1
    | exact hfit4.of_le (by omega)
    | exact haux.2.2.2.2.2.1 | exact haux.2.2.2.2.2.2.1 | exact haux.2.2.2.2.2.2.2.1
    | exact haux.2.2.2.2.2.2.2.2.1 | exact haux.2.2.2.2.2.2.2.2.2.1
    | exact haux.2.2.2.2.2.2.2.2.2.2

private theorem sharedOuterStep_aux {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env)
    {sra swa srp swp src srs sz}
    (B : HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz)
    {i : ℕ} {s : Memory.State} (hs : C.Inv s) (hi : i < 2 * env.L0)
    (hacc : ∀ m < 2 * env.L0, C.accAt s.mem m < 2 ^ env.c)
    (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    sra w (env, i) s ∧
    let s₁ := (Memory.spec 0).clientState s (ops.readAcc (env, i))
    let uLimb := (Memory.spec 0).clientResult s (ops.readAcc (env, i))
    iterationSafe (innerClmulStepProg ops) (SharedInnerPre ops sra swa srp swp src srs sz) w
      (env, (i, uLimb)) (2 * env.L0) (0, env.rVal) s₁ := by
  obtain ⟨_, _, _, hu_eq, hs1_eq⟩ := framedTriple_iff_realization.mp (C.readAcc_ft hs hi)
  refine ⟨B.ra s i hs hi, ?_⟩
  rw [hs1_eq, hu_eq]
  exact (innerClmulLoop_framedTriple C (SharedInnerPre ops sra swa srp swp src srs sz) hs hi
    (hacc i hi) hprod fun m hm t ht _ hprod' =>
      ⟨tStep, S, C, B, ht, hi, hm, hacc i hi, C.hr_fit.of_le (Nat.shiftRight_le _ _), hprod'⟩).1

/-- Parameterized `Realizes .exact` certificate for `outerClmulStepProg`. -/
theorem realizes_outerClmulStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hra : Realizes .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      sra (fun _ _ => 0))
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      src (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swp (fun _ _ => 0)) :
    Realizes .exact (outerClmulStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedOuterPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  have hinner := realizes_innerClmulStepProg (sra := sra) (swa := swa) (srs := srs) (sz := sz)
    ops hrc hrp hwp
  have hin_cost : ∀ x s, 1 ≤ memoryCost (innerClmulStepProg ops x) s := fun x s => by
    unfold innerClmulStepProg; rw [memoryCost_bind']
    exact Nat.le_trans (ops.readClmul_cost _ s) (Nat.le_add_right _ _)
  realize [hra, hinner]
  all_goals (
    rcases d with ⟨env, i⟩
    obtain ⟨tStep, S, C, B, hs, hi, hacc, hprod⟩ := h
    dsimp only at *
    have haux := sharedOuterStep_aux C B hs hi hacc hprod)
  all_goals first
    | exact haux.1 | exact B.hfit4.of_le (by omega)
    | exact iterationSafe_imp haux.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- Parameterized `RealizesBounded .exact` certificate for `outerClmulStepProg`. -/
theorem realizesBounded_outerClmulStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hra : RealizesBounded .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      sra (fun _ _ => 0))
    (hrc : RealizesBounded .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      src (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwp : RealizesBounded .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swp (fun _ _ => 0)) :
    RealizesBounded .exact (outerClmulStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedOuterPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  have hinner := realizesBounded_innerClmulStepProg (sra := sra) (swa := swa) (srs := srs)
    (sz := sz) ops hrc hrp hwp
  have hin_cost : ∀ x s, 1 ≤ memoryCost (innerClmulStepProg ops x) s := fun x s => by
    unfold innerClmulStepProg; rw [memoryCost_bind']
    exact Nat.le_trans (ops.readClmul_cost _ s) (Nat.le_add_right _ _)
  realize [hra, hinner]
  all_goals (
    rcases d with ⟨env, i⟩
    obtain ⟨tStep, S, C, B, hs, hi, hacc, hprod⟩ := h
    dsimp only at *
    have haux := sharedOuterStep_aux C B hs hi hacc hprod)
  all_goals first
    | exact haux.1 | exact B.hfit4.of_le (by omega)
    | exact iterationSafe_imp haux.2 (fun _ => rfl) (fun _ _ hs => hs)

private theorem sharedReduceAdd_low_aux {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env)
    {sra swa srp swp src srs sz}
    (B : HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz)
    {coeffIdx m : ℕ} {s : Memory.State} (hs : C.Inv s) (hcoeff : coeffIdx < env.k)
    (hm_low : m < env.L0) (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let seedLimb := (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let s₃ := (Memory.spec 0).clientState s₂ (ops.readProd (env, 3 * env.L0 + m))
    let p3 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, 3 * env.L0 + m))
    let s₄ := (Memory.spec 0).clientState s₃ (ops.readProd (env, 2 * env.L0 + m))
    let p2 := (Memory.spec 0).clientResult s₃ (ops.readProd (env, 2 * env.L0 + m))
    srp w (env, 3 * env.L0 + m) s₂ ∧ srp w (env, 2 * env.L0 + m) s₃ ∧
    Fits w (((p0 ^^^ p3) ^^^ p2) ^^^ seedLimb) ∧
    swa w ((env, m), ((p0 ^^^ p3) ^^^ p2) ^^^ seedLimb) s₄ ∧
    Fits w (p0 ^^^ p3) ∧ Fits w ((p0 ^^^ p3) ^^^ p2) := by
  have hpowc : Fits w (2 ^ env.c) := Nat.pow_lt_pow_right Nat.one_lt_two C.hc_lt_w
  obtain ⟨_, _, _, hseed_eq, hs1⟩ :=
    framedTriple_iff_realization.mp (C.readSeed_ft (m := m) ⟨coeffIdx, hcoeff⟩ hs (by omega))
  dsimp only at hseed_eq hs1
  obtain ⟨_, _, _, hp0_eq, hs2⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : m < 4 * env.L0))
  obtain ⟨_, _, _, hp3_eq, hs3⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : 3 * env.L0 + m < 4 * env.L0))
  obtain ⟨_, _, _, hp2_eq, hs4⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : 2 * env.L0 + m < 4 * env.L0))
  have hx03_lt : ((Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 3 * env.L0 + m))) < 2 ^ env.c :=
    Nat.xor_lt_two_pow (hp0_eq ▸ hprod m (by omega)) (hp3_eq ▸ hprod _ (by omega))
  have hx032_lt : (((Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 3 * env.L0 + m))) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 2 * env.L0 + m))) < 2 ^ env.c :=
    Nat.xor_lt_two_pow hx03_lt (hp2_eq ▸ hprod _ (by omega))
  have hx_lt : (((Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 3 * env.L0 + m))) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, 2 * env.L0 + m))) ^^^
      (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow hx032_lt (hseed_eq ▸ getLimb_lt _ _ _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1, hs2]; exact B.rp s _ hs (by omega)
  · rw [hs1, hs2, hs3]; exact B.rp s _ hs (by omega)
  · rw [hs1, hs2, hs3]; exact hx_lt.trans hpowc
  · rw [hs1, hs2, hs3, hs4]; exact B.wa s m _ hs (by omega) hx_lt
  · rw [hs1, hs2]; exact hx03_lt.trans hpowc
  · rw [hs1, hs2, hs3]; exact hx032_lt.trans hpowc

private theorem sharedReduceAdd_high_aux {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env)
    {sra swa srp swp src srs sz}
    (B : HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz)
    {coeffIdx m : ℕ} {s : Memory.State} (hs : C.Inv s) (hcoeff : coeffIdx < env.k)
    (hm : m < 2 * env.L0) (hprod : ∀ d < 4 * env.L0, C.prodAt s.mem d < 2 ^ env.c) :
    let s₁ := (Memory.spec 0).clientState s (ops.readSeedLimb ((env, coeffIdx), m))
    let seedLimb := (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m))
    let s₂ := (Memory.spec 0).clientState s₁ (ops.readProd (env, m))
    let p0 := (Memory.spec 0).clientResult s₁ (ops.readProd (env, m))
    let s₃ := (Memory.spec 0).clientState s₂ (ops.readProd (env, env.L0 + m))
    let p1 := (Memory.spec 0).clientResult s₂ (ops.readProd (env, env.L0 + m))
    srs w ((env, coeffIdx), m) s ∧ srp w (env, m) s₁ ∧
    srp w (env, env.L0 + m) s₂ ∧ Fits w ((p0 ^^^ p1) ^^^ seedLimb) ∧
    swa w ((env, m), (p0 ^^^ p1) ^^^ seedLimb) s₃ ∧ Fits w (p0 ^^^ p1) := by
  have hpowc : Fits w (2 ^ env.c) := Nat.pow_lt_pow_right Nat.one_lt_two C.hc_lt_w
  obtain ⟨_, _, _, hseed_eq, hs1⟩ :=
    framedTriple_iff_realization.mp (C.readSeed_ft ⟨coeffIdx, hcoeff⟩ hs hm)
  dsimp only at hseed_eq hs1
  obtain ⟨_, _, _, hp0_eq, hs2⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : m < 4 * env.L0))
  obtain ⟨_, _, _, hp1_eq, hs3⟩ :=
    framedTriple_iff_realization.mp (C.readProd_ft hs (by omega : env.L0 + m < 4 * env.L0))
  have hx01_lt : (Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, env.L0 + m)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow (hp0_eq ▸ hprod m (by omega)) (hp1_eq ▸ hprod _ (by omega))
  have hx_lt : (Memory.spec 0).clientResult s (ops.readProd (env, m)) ^^^
      (Memory.spec 0).clientResult s (ops.readProd (env, env.L0 + m)) ^^^
      (Memory.spec 0).clientResult s (ops.readSeedLimb ((env, coeffIdx), m)) < 2 ^ env.c :=
    Nat.xor_lt_two_pow hx01_lt (hseed_eq ▸ getLimb_lt _ _ _)
  refine ⟨B.rs s coeffIdx m hs hcoeff hm, hs1.symm ▸ B.rp s m hs (by omega), ?_, ?_, ?_, ?_⟩
  · rw [hs1, hs2]; exact B.rp s _ hs (by omega)
  · rw [hs1, hs2]; exact hx_lt.trans hpowc
  · rw [hs1, hs2, hs3]; exact B.wa s m _ hs hm hx_lt
  · rw [hs1, hs2]; exact hx01_lt.trans hpowc

/-- Parameterized `Realizes .exact` certificate for `reduceAddStepProg`. -/
theorem realizes_reduceAddStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hrs : Realizes .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      srs (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwa : Realizes .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swa (fun _ _ => 0)) :
    Realizes .exact (reduceAddStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedReduceAddPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  realize [hrs, hrp, hwa]
  all_goals (
    rcases d with ⟨⟨env, coeffIdx⟩, m⟩
    obtain ⟨tStep, S, C, B, hs, hcoeff, hm, hprod⟩ := h
    dsimp only at *
    try simp only [not_lt] at *
    have hhi := sharedReduceAdd_high_aux C B hs hcoeff hm hprod
    have hfit4 := B.hfit4)
  all_goals first
    | exact hhi.1 | exact hhi.2.1 | exact hfit4.of_le (by omega)
    | exact hhi.2.2.1 | exact hhi.2.2.2.1 | exact hhi.2.2.2.2.1 | exact hhi.2.2.2.2.2
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.2.2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.2.2.2)

/-- Parameterized `RealizesBounded .exact` certificate for `reduceAddStepProg`. -/
theorem realizesBounded_reduceAddStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hrs : RealizesBounded .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      srs (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwa : RealizesBounded .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swa (fun _ _ => 0)) :
    RealizesBounded .exact (reduceAddStepProg ops)
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedReduceAddPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  realize [hrs, hrp, hwa]
  all_goals (
    rcases d with ⟨⟨env, coeffIdx⟩, m⟩
    obtain ⟨tStep, S, C, B, hs, hcoeff, hm, hprod⟩ := h
    dsimp only at *
    try simp only [not_lt] at *
    have hhi := sharedReduceAdd_high_aux C B hs hcoeff hm hprod
    have hfit4 := B.hfit4)
  all_goals first
    | exact hhi.1 | exact hhi.2.1 | exact hfit4.of_le (by omega)
    | exact hhi.2.2.1 | exact hhi.2.2.2.1 | exact hhi.2.2.2.2.1 | exact hhi.2.2.2.2.2
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.2.2.1)
    | (have hm_low : m < env.L0 := by assumption
       exact (sharedReduceAdd_low_aux C B hs hcoeff hm_low hprod).2.2.2.2.2)

private theorem sharedHornerStep_aux {ops : HornerOps} {w tStep : ℕ} {S : Set ℕ}
    {env : HornerEnv} (C : HornerContract ops w tStep S env)
    {sra swa srp swp src srs sz}
    (B : HornerSafeBridge ops w tStep S env C sra swa srp swp src srs sz)
    {accVal j : ℕ} {s : Memory.State} (hs : C.Inv s) (hj : j < env.k)
    (hacc_deg : accVal < 2 ^ (2 * 3 ^ tStep))
    (hacc : ∀ m < 2 * env.L0, C.accAt s.mem m = getLimb env.c accVal m) :
    let s₁ := (Memory.spec 0).clientState s (ops.zeroProd env)
    let s₂ := (Memory.spec 0).clientState s₁
      (iterate (outerClmulStepProg ops) env (2 * env.L0) 0)
    sz w env s ∧
    iterationSafe (outerClmulStepProg ops) (SharedOuterPre ops sra swa srp swp src srs sz)
      w env (2 * env.L0) 0 s₁ ∧
    iterationSafe (reduceAddStepProg ops) (SharedReduceAddPre ops sra swa srp swp src srs sz)
      w (env, env.k - 1 - j) (2 * env.L0) 0 s₂ := by
  obtain ⟨_, _, _, hs₁, _, hacc₁, hprod₁⟩ := framedTriple_iff_realization.mp (C.zeroProd_ft hs)
  have hacc₁' : ∀ m < 2 * env.L0, C.accAt _ m = getLimb env.c accVal m :=
    fun m hm => (hacc₁ m hm).trans (hacc m hm)
  have hOut := outerClmulLoop_framedTriple C (SharedOuterPre ops sra swa srp swp src srs sz)
    hs₁ hacc_deg hacc₁' hprod₁ fun i hi t ht _ hacc' hprod' =>
      ⟨tStep, S, C, B, ht, hi, fun m hm => (hacc' m hm).symm ▸ getLimb_lt _ _ _, hprod'⟩
  obtain ⟨_, _, _, hs₂, _, hprod₂⟩ := framedTriple_iff_realization.mp hOut.2
  have hP_lt : clmul accVal env.rVal < 2 ^ (4 * env.L0 * env.c) := by
    rw [show 4 * env.L0 * env.c = 2 * (2 * env.L0 * env.c) by ring, C.two_L0_c]
    exact clmul_lt_two_pow_two_mul hacc_deg C.hr_deg
  have hRed := reduceAddLoop_framedTriple C (SharedReduceAddPre ops sra swa srp swp src srs sz)
    ⟨env.k - 1 - j, by omega⟩ hs₂ hP_lt hprod₂ fun m hm t ht _ hprod' =>
      ⟨tStep, S, C, B, ht, by omega, hm, fun d hd => (hprod' d hd).symm ▸ getLimb_lt _ _ _⟩
  exact ⟨B.zp s hs, hOut.1, hRed.1⟩

/-- Parameterized `Realizes .exact` certificate for `hornerStepProg`. -/
theorem realizes_hornerStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hz : Realizes .exact ops.zeroProd
      (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := Unit)) sz (fun _ _ => 0))
    (hra : Realizes .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      sra (fun _ _ => 0))
    (hwa : Realizes .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swa (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swp (fun _ _ => 0))
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      src (fun _ _ => 0))
    (hrs : Realizes .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      srs (fun _ _ => 0)) :
    Realizes .exact (hornerStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedHornerPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  have hout := realizes_outerClmulStepProg (swa := swa) (srs := srs) (sz := sz) ops hra hrc hrp hwp
  have hred := realizes_reduceAddStepProg (sra := sra) (swp := swp) (src := src) (sz := sz)
    ops hrs hrp hwa
  have hout_cost : ∀ x s, 1 ≤ memoryCost (outerClmulStepProg ops x) s := fun x s => by
    unfold outerClmulStepProg; rw [memoryCost_bind']
    exact Nat.le_trans (ops.readAcc_cost _ s) (Nat.le_add_right _ _)
  have hred_cost : ∀ x s, 1 ≤ memoryCost (reduceAddStepProg ops x) s := fun x s => by
    unfold reduceAddStepProg; rw [memoryCost_bind']
    exact Nat.le_trans (ops.readSeedLimb_cost _ s) (Nat.le_add_right _ _)
  realize [hz, hout, hred]
  all_goals (
    rcases d with ⟨env, j⟩
    obtain ⟨tStep, S, C, B, accVal, hacc_deg, hs, hj, hacc⟩ := h
    dsimp only at *
    have haux := sharedHornerStep_aux C B hs hj hacc_deg hacc)
  all_goals first
    | exact B.hfit4.of_le (by omega) | exact B.hfitK.of_le (by omega)
    | exact haux.1
    | exact iterationSafe_imp haux.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp haux.2.2 (fun _ => rfl) fun _ _ hs => by
        dsimp only at *; exact ⟨⟨by omega, by omega⟩, hs⟩

/-- Parameterized `Realizes .exact` certificate for the bounded Horner iteration loop. -/
theorem realizes_hornerLoopProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hz : Realizes .exact ops.zeroProd
      (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := Unit)) sz (fun _ _ => 0))
    (hra : Realizes .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      sra (fun _ _ => 0))
    (hwa : Realizes .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swa (fun _ _ => 0))
    (hrp : Realizes .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwp : Realizes .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swp (fun _ _ => 0))
    (hrc : Realizes .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      src (fun _ _ => 0))
    (hrs : Realizes .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      srs (fun _ _ => 0)) :
    Realizes .exact (fun ((env, st₀), fuel) => iterate (hornerStepProg ops) env fuel st₀)
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe (hornerStepProg ops)
          (SharedHornerPre ops sra swa srp swp src srs sz) w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := ℕ))
    (realizes_hornerStepProg ops hz hra hwa hrp hwp hrc hrs) fun _ s => by
      unfold hornerStepProg
      rw [memoryCost_bind']
      exact Nat.le_trans (ops.zeroProd_cost _ s) (Nat.le_add_right _ _)

/-- Parameterized `RealizesBounded .exact` certificate for `hornerStepProg`. -/
theorem realizesBounded_hornerStepProg (ops : HornerOps)
    {sra swa srp swp src srs sz}
    (hz : RealizesBounded .exact ops.zeroProd
      (WordEncoding.encode (α := HornerEnv)) (WordEncoding.encode (α := Unit)) sz (fun _ _ => 0))
    (hra : RealizesBounded .exact ops.readAcc
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      sra (fun _ _ => 0))
    (hwa : RealizesBounded .exact ops.writeAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swa (fun _ _ => 0))
    (hrp : RealizesBounded .exact ops.readProd
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      srp (fun _ _ => 0))
    (hwp : RealizesBounded .exact ops.writeProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      swp (fun _ _ => 0))
    (hrc : RealizesBounded .exact ops.readClmul
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      src (fun _ _ => 0))
    (hrs : RealizesBounded .exact ops.readSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      srs (fun _ _ => 0)) :
    RealizesBounded .exact (hornerStepProg ops)
      (WordEncoding.encode (α := HornerEnv × ℕ)) (WordEncoding.encode (α := ℕ))
      (SharedHornerPre ops sra swa srp swp src srs sz) (fun _ _ => 0) := by
  have hout := realizesBounded_outerClmulStepProg (swa := swa) (srs := srs) (sz := sz)
    ops hra hrc hrp hwp
  have hred := realizesBounded_reduceAddStepProg (sra := sra) (swp := swp) (src := src) (sz := sz)
    ops hrs hrp hwa
  have hout_cost : ∀ x s, 1 ≤ memoryCost (outerClmulStepProg ops x) s := fun x s => by
    unfold outerClmulStepProg; rw [memoryCost_bind']
    exact Nat.le_trans (ops.readAcc_cost _ s) (Nat.le_add_right _ _)
  have hred_cost : ∀ x s, 1 ≤ memoryCost (reduceAddStepProg ops x) s := fun x s => by
    unfold reduceAddStepProg; rw [memoryCost_bind']
    exact Nat.le_trans (ops.readSeedLimb_cost _ s) (Nat.le_add_right _ _)
  realize [hz, hout, hred]
  all_goals (
    rcases d with ⟨env, j⟩
    obtain ⟨tStep, S, C, B, accVal, hacc_deg, hs, hj, hacc⟩ := h
    dsimp only at *
    have haux := sharedHornerStep_aux C B hs hj hacc_deg hacc)
  all_goals first
    | exact B.hfit4.of_le (by omega) | exact B.hfitK.of_le (by omega)
    | exact haux.1
    | exact iterationSafe_imp haux.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp haux.2.2 (fun _ => rfl) fun _ _ hs => by
        dsimp only at *; exact ⟨⟨by omega, by omega⟩, hs⟩

/-! ## Section 5: `RuntimeReducedKWise` instantiation -/

private def rwkHornerEnv (hp : HashParams) (hashBase scratchBase rVal : ℕ) : HornerEnv :=
  ⟨hpC hp, hpMaskC hp, hpC hp, hpL0 hp, hpK hp, rVal,
   hashBase, hpSeedWords hp, scratchBase, hpP hp, hpMaskP hp, hpTwoC hp, hpMask2C hp⟩

private def rwkReadAcc (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  Memory.read (x.1.aux2 + x.2)

private def rwkWriteAcc (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  Memory.write (x.1.1.aux2 + x.1.2) x.2

private def rwkReadProd (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  Memory.read (x.1.aux2 + accWords + x.2)

private def rwkWriteProd (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  Memory.write (x.1.1.aux2 + accWords + x.1.2) x.2

private def rwkReadClmul (x : HornerEnv × ℕ) : Memory.Prog ℕ := do
  let tBase := x.1.aux0 + x.1.aux1
  let word ← Memory.read (tBase + (x.2 >>> x.1.aux3))
  let sh := (x.2 &&& x.1.aux4) * x.1.aux5
  pure ((word >>> sh) &&& x.1.aux6)

private def rwkReadSeedLimb (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog ℕ :=
  Memory.read (x.1.1.aux0 + (1 + 2 * x.1.1.L0 * x.1.2) + x.2)

private def rwkZeroProd (env : HornerEnv) : Memory.Prog Unit := do
  Memory.write (env.aux2 + accWords) 0
  let _ ← iterate zeroWordsStepProg (env.aux2 + accWords) (4 * env.L0) 0

private def rwkHornerOps : HornerOps where
  readAcc := rwkReadAcc
  writeAcc := rwkWriteAcc
  readProd := rwkReadProd
  writeProd := rwkWriteProd
  readClmul := rwkReadClmul
  readSeedLimb := rwkReadSeedLimb
  zeroProd := rwkZeroProd
  readAcc_cost := fun _ _ => le_rfl
  readClmul_cost := fun _ _ => by unfold rwkReadClmul; rw [memoryCost_bind']; exact le_rfl
  readSeedLimb_cost := fun _ _ => le_rfl
  zeroProd_cost := fun _ _ => by
    unfold rwkZeroProd; rw [memoryCost_bind']; change 1 ≤ 1 + _; omega

private def rwkSra (_w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, m), s => env.aux2 + m < s.frontier

private def rwkSwa (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, m), v), s => env.aux2 + m < s.frontier ∧ Fits w v

private def rwkSrp (_w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, d), s => env.aux2 + accWords + d < s.frontier

private def rwkSwp (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, d), v), s => env.aux2 + accWords + d < s.frontier ∧ Fits w v

private def rwkSrc (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, idx), s =>
    Fits w (env.aux0 + env.aux1 + (idx >>> env.aux3)) ∧
    env.aux0 + env.aux1 + (idx >>> env.aux3) < s.frontier ∧
    Fits w ((idx &&& env.aux4) * env.aux5) ∧ (idx &&& env.aux4) * env.aux5 < w

private def rwkSrs (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, coeffIdx), m), s =>
    Fits w (2 * env.L0) ∧ env.aux0 + (1 + 2 * env.L0 * coeffIdx) + m < s.frontier

private def rwkSz (_w : ℕ) : HornerEnv → Memory.State → Prop
  | env, s => env.aux2 + accWords < s.frontier ∧ env.aux2 + accWords + 4 * env.L0 ≤ s.frontier

private theorem realizesBounded_rwkReadAcc :
    RealizesBounded .exact rwkReadAcc (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) rwkSra (fun _ _ => 0) := by
  realize; rcases d with ⟨env, m⟩; dsimp only [rwkSra] at h; wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkWriteAcc :
    RealizesBounded .exact rwkWriteAcc
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      rwkSwa (fun _ _ => 0) := by
  realize; rcases d with ⟨⟨env, m⟩, v⟩; dsimp only [rwkSwa] at h; wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkReadProd :
    RealizesBounded .exact rwkReadProd (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) rwkSrp (fun _ _ => 0) := by
  realize; rcases d with ⟨env, dd⟩; dsimp only [rwkSrp] at h; wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkWriteProd :
    RealizesBounded .exact rwkWriteProd
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      rwkSwp (fun _ _ => 0) := by
  realize; rcases d with ⟨⟨env, dd⟩, v⟩; dsimp only [rwkSwp] at h; wram_omega [hmem.frontier_fits]

private theorem realizesBounded_rwkReadClmul :
    RealizesBounded .exact rwkReadClmul (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) rwkSrc (fun _ _ => 0) := by
  realize
  all_goals (rcases d with ⟨env, idx⟩; dsimp only [rwkSrc] at h)
  all_goals first | exact h.1 | exact h.2.2.1

private theorem realizesBounded_rwkReadSeedLimb :
    RealizesBounded .exact rwkReadSeedLimb
      (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      rwkSrs (fun _ _ => 0) := by
  realize
  all_goals (rcases d with ⟨⟨env, cIdx⟩, m⟩; dsimp only [rwkSrs] at h)
  all_goals first | exact h.1 | wram_omega [hmem.frontier_fits]

private theorem iterationSafe_comp {δ δ' σ : Type} (f' : δ × σ → Memory.Prog σ)
    (f : δ' × σ → Memory.Prog σ) (g : δ → δ') (hfg : ∀ x, f' x = f (g x.1, x.2))
    (P : ℕ → δ × σ → Memory.State → Prop) (Q : ℕ → δ' × σ → Memory.State → Prop)
    (w : ℕ) (d : δ) (n : ℕ) (a : σ) (s : Memory.State)
    (hPQ : ∀ a s, Q w (g d, a) s → P w (d, a) s)
    (hsafe : iterationSafe f Q w (g d) n a s) :
    iterationSafe f' P w d n a s := by
  induction n generalizing a s with
  | zero => trivial
  | succ n ih =>
    refine ⟨hPQ a s hsafe.1, ?_⟩
    rw [hfg (d, a)]
    exact ih _ _ hsafe.2

private theorem realizesBounded_rwkZeroProd :
    RealizesBounded .exact rwkZeroProd (WordEncoding.encode (α := HornerEnv))
      (WordEncoding.encode (α := Unit)) rwkSz (fun _ _ => 0) := by
  have hz := realizesBounded_zeroWordsStep
  realize [hz]
  all_goals (dsimp only [rwkSz] at h)
  all_goals first
    | wram_omega [hmem.frontier_fits]
    | exact iterationSafe_comp (fun x => zeroWordsStepProg (x.1.1.aux2 + accWords, x.2))
        zeroWordsStepProg (fun x => x.1.aux2 + accWords) (fun _ => rfl) _ ZeroWordsStepPre
        w (d, ()) (4 * d.L0) 0 _ (fun _ _ hs => ⟨by wram_omega [hmem.frontier_fits], hs⟩)
        (zeroWordsLoop_spec (w := w) (baseAddr := d.aux2 + accWords) (n := 4 * d.L0)
          (s₀ := _) (by dsimp only; wram_omega)).1

private def rwkInv (w w₀ b b' k hashBase : ℕ) (θ : ReducedPolySeed w₀ b b' k)
    (s₀ t : Memory.State) : Prop :=
  t.frontier = s₀.frontier ∧
  ReducedKWise.TableRep hashBase w w₀ b b' k t.mem ∧
  ReducedKWise.SeedRep hashBase w₀ b b' k θ t.mem

private theorem rwkWriteAcc_ft {w w₀ b b' k hashBase scratchBase rVal m val : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {s₀ t : Memory.State}
    (hc_lt : 2 * rChunk w₀ b b' < w) (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (ht : rwkInv w w₀ b b' k hashBase θ s₀ t)
    (hm : m < 2 * rHalf w₀ b b') (hv : val < 2 ^ rChunk w₀ b b') :
    Memory.FramedTriple w t
      (rwkHornerOps.writeAcc ((rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
        m), val)) 1 (Set.Ico scratchBase (scratchBase + scratchWords)) fun _ t' =>
      rwkInv w w₀ b b' k hashBase θ s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ d < 4 * rHalf w₀ b b', t'.mem (scratchBase + accWords + d) =
        t.mem (scratchBase + accWords + d)) ∧
      ∀ i < 2 * rHalf w₀ b b', t'.mem (scratchBase + i) =
        if i = m then val else t.mem (scratchBase + i) := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
  have hc : rChunk w₀ b b' < w := by omega
  obtain ⟨hfr, htab, hseed⟩ := ht
  unfold rwkHornerOps rwkWriteAcc
  dsimp only [rwkHornerEnv]
  refine Memory.FramedTriple.write (w := w) (a := scratchBase + m) (v := val)
    (S := Set.Ico scratchBase (scratchBase + scratchWords))
    (by wram_omega) (hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two hc))
    (by simp only [Set.mem_Ico]; wram_omega) ⟨⟨hfr,
      tableRep_congr htab fun a h1 h2 => (Function.update_of_ne (by wram_omega) _ _).symm,
      seedRep_congr (w := w) hseed fun a h1 h2 =>
        (Function.update_of_ne (by wram_omega) _ _).symm⟩,
    rfl, fun d hd => Function.update_of_ne (by wram_omega) _ _, fun i hi => ?_⟩
  rcases eq_or_ne i m with rfl | hne
  · simp only [Function.update_self, ↓reduceIte]
  · dsimp only; rw [Function.update_of_ne (by omega)]; simp only [hne, ↓reduceIte]

private theorem rwkWriteProd_ft {w w₀ b b' k hashBase scratchBase rVal d val : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {s₀ t : Memory.State}
    (hc_lt : 2 * rChunk w₀ b b' < w) (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (ht : rwkInv w w₀ b b' k hashBase θ s₀ t)
    (hd : d < 4 * rHalf w₀ b b') (hv : val < 2 ^ rChunk w₀ b b') :
    Memory.FramedTriple w t
      (rwkHornerOps.writeProd ((rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
        d), val)) 1 (Set.Ico scratchBase (scratchBase + scratchWords)) fun _ t' =>
      rwkInv w w₀ b b' k hashBase θ s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ i < 2 * rHalf w₀ b b', t'.mem (scratchBase + i) = t.mem (scratchBase + i)) ∧
      ∀ j < 4 * rHalf w₀ b b', t'.mem (scratchBase + accWords + j) =
        if j = d then val else t.mem (scratchBase + accWords + j) := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
  have hc : rChunk w₀ b b' < w := by omega
  obtain ⟨hfr, htab, hseed⟩ := ht
  unfold rwkHornerOps rwkWriteProd
  dsimp only [rwkHornerEnv]
  refine Memory.FramedTriple.write (w := w) (a := scratchBase + accWords + d) (v := val)
    (S := Set.Ico scratchBase (scratchBase + scratchWords))
    (by wram_omega) (hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two hc))
    (by simp only [Set.mem_Ico]; wram_omega) ⟨⟨hfr,
      tableRep_congr htab fun a h1 h2 => (Function.update_of_ne (by wram_omega) _ _).symm,
      seedRep_congr (w := w) hseed fun a h1 h2 =>
        (Function.update_of_ne (by wram_omega) _ _).symm⟩,
    rfl, fun i hi => Function.update_of_ne (by wram_omega) _ _, fun j hj => ?_⟩
  rcases eq_or_ne j d with rfl | hne
  · simp only [Function.update_self, ↓reduceIte]
  · dsimp only; rw [Function.update_of_ne (by omega)]; simp only [hne, ↓reduceIte]

private theorem rwkReadClmul_ft {w w₀ b b' k hashBase scratchBase rVal u v : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {s₀ t : Memory.State}
    (_hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (ht : rwkInv w w₀ b b' k hashBase θ s₀ t)
    (hu : u < 2 ^ rChunk w₀ b b') (hv : v < 2 ^ rChunk w₀ b b') :
    Memory.FramedTriple w t (rwkHornerOps.readClmul
      (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
        (u <<< rChunk w₀ b b') + v)) 1 ∅ fun r t' => r = clmul u v ∧ t' = t := by
  obtain ⟨hfr, htab, _⟩ := ht
  obtain ⟨hidx_lt, _⟩ := clmul_limb_bounds le_rfl hu hv
  have hwIdx_lt := shiftRight_lt_reducedTableWords (w := w) hidx_lt
  unfold rwkHornerOps rwkReadClmul
  dsimp only [rwkHornerEnv, hpC_mk, hpP_mk, hpMaskP_mk, hpTwoC_mk, hpMask2C_mk, hpSeedWords_mk]
  have hR := Memory.FramedTriple.read (w := w) (S := ∅) (s := t)
    (a := hashBase + ReducedKWise.seedWords w₀ b b' k +
      (((u <<< rChunk w₀ b b') + v) >>> rPack w w₀ b b'))
    (by dsimp only [ReducedKWise.space] at hfr_h; wram_omega)
    (Q := fun word t' => word = t.mem _ ∧ t' = t) ⟨rfl, rfl⟩
  refine hR.call_eq (c₂ := 0) (Set.empty_subset _) ?_
  refine Memory.FramedTriple.pure ⟨?_, rfl⟩
  have hidx_u : ((u <<< rChunk w₀ b b') + v) >>> rChunk w₀ b b' = u := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, mul_comm u,
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hv, Nat.add_zero]
  have hidx_v : ((u <<< rChunk w₀ b b') + v) &&& (2 ^ rChunk w₀ b b' - 1) = v := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
  change getLimb (2 * rChunk w₀ b b')
    (t.mem (ReducedKWise.tabBase hashBase w₀ b b' k +
      (((u <<< rChunk w₀ b b') + v) >>> rPack w w₀ b b')))
    (((u <<< rChunk w₀ b b') + v) &&& (2 ^ rPack w w₀ b b' - 1)) = _
  rw [htab.2 _ hidx_lt, hidx_u, hidx_v]

private theorem rwkZeroProd_ft {w w₀ b b' k hashBase scratchBase rVal : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {s₀ t : Memory.State}
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (ht : rwkInv w w₀ b b' k hashBase θ s₀ t) :
    Memory.FramedTriple w t
      (rwkHornerOps.zeroProd (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal))
      (1 + 4 * rHalf w₀ b b') (Set.Ico scratchBase (scratchBase + scratchWords)) fun _ t' =>
      rwkInv w w₀ b b' k hashBase θ s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ i < 2 * rHalf w₀ b b', t'.mem (scratchBase + i) = t.mem (scratchBase + i)) ∧
      ∀ d < 4 * rHalf w₀ b b', t'.mem (scratchBase + accWords + d) = 0 := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  obtain ⟨hfr, htab, hseed⟩ := ht
  have hW := Memory.FramedTriple.write (w := w) (s := t) (a := scratchBase + accWords) (v := 0)
    (S := Set.Ico scratchBase (scratchBase + scratchWords))
    (by wram_omega) (Nat.two_pow_pos w) (by simp only [Set.mem_Ico]; wram_omega)
    (Q := fun _ t₁ => t₁ = ⟨Function.update t.mem (scratchBase + accWords) 0, t.frontier⟩) rfl
  unfold rwkHornerOps rwkZeroProd
  dsimp only [rwkHornerEnv, hpL0_mk]
  refine hW.call (c₂ := 4 * rHalf w₀ b b') subset_rfl fun _ t₁ ht₁ _ => ?_
  obtain ⟨_, hv_z, hcost_z, hfr_z, hz_mem, hout_z⟩ :=
    zeroWordsLoop_spec (w := w) (baseAddr := scratchBase + accWords)
      (n := 4 * rHalf w₀ b b') (s₀ := t₁) (by rw [ht₁]; wram_omega)
  have hIt := (Memory.FramedTriple.of_realization
      (S := Set.Ico scratchBase (scratchBase + scratchWords)) hv_z hfr_z fun a hne => by
        by_contra hnot
        rw [Set.mem_Ico] at hnot
        exact hne (hout_z a (by wram_omega))).mono hcost_z fun _ _ h => h
  refine hIt.call (c₂ := 0) subset_rfl fun _ t' ⟨_, ht'⟩ _ => ?_
  rw [ht']
  have hfr_z' : ((Memory.spec 0).clientState t₁
      (iterate zeroWordsStepProg (scratchBase + accWords)
        (4 * rHalf w₀ b b') 0)).frontier = t.frontier := by
    rw [hfr_z, ht₁]
  refine Memory.FramedTriple.pure ⟨⟨hfr_z'.trans hfr,
    tableRep_congr htab fun a h1 h2 => ?_,
    seedRep_congr (w := w) hseed fun a h1 h2 => ?_⟩, hfr_z', fun i hi => ?_, hz_mem⟩
  · have hupd : t₁.mem a = t.mem a := by
      rw [ht₁]; exact Function.update_of_ne (by wram_omega) _ _
    exact ((hout_z a (by wram_omega)).trans hupd).symm
  · have hupd : t₁.mem a = t.mem a := by
      rw [ht₁]; exact Function.update_of_ne (by wram_omega) _ _
    exact ((hout_z a (by wram_omega)).trans hupd).symm
  · rw [hout_z _ (Or.inl (by wram_omega)), ht₁]; exact Function.update_of_ne (by wram_omega) _ _

private def rwkContract {w w₀ b b' k hashBase scratchBase rVal : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {s₀ : Memory.State}
    (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (hr_fit : Fits w rVal) (hr_lt : rVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b')) :
    HornerContract rwkHornerOps w (rStep w₀ b b')
      (Set.Ico scratchBase (scratchBase + scratchWords))
      (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal) where
  accAt := fun mem m => mem (scratchBase + m)
  prodAt := fun mem d => mem (scratchBase + accWords + d)
  Inv := rwkInv w w₀ b b' k hashBase θ s₀
  θ := θ.2
  costs := ⟨1, 1, 1, 1, 1, 1, 1 + 4 * rHalf w₀ b b'⟩
  hw_pos := by omega
  hc_pos := reducedChunkBits_pos _
  hc_le_b := le_rfl
  h2b_lt_w := hc_lt
  hmc := rfl
  hL0_pos := reducedHalfLimbs_pos _
  hmul := reducedHalfLimbs_mul_chunkBits _
  hr_fit := hr_fit
  hr_deg := (reducedLimbCount_mul_chunkBits _).symm ▸ hr_lt
  readAcc_ft := fun {t m} ⟨hfr, _, _⟩ hm => by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    unfold rwkHornerOps rwkReadAcc; dsimp only [rwkHornerEnv, hpL0_mk] at hm ⊢
    exact Memory.FramedTriple.read (w := w) (S := ∅) (s := t) (a := scratchBase + m)
      (by wram_omega) ⟨rfl, rfl⟩
  writeAcc_ft := fun ht hm hv => rwkWriteAcc_ft hc_lt hfr_s hdisj ht hm hv
  readProd_ft := fun {t d} ⟨hfr, _, _⟩ hd => by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    unfold rwkHornerOps rwkReadProd; dsimp only [rwkHornerEnv, hpL0_mk] at hd ⊢
    exact Memory.FramedTriple.read (w := w) (S := ∅) (s := t) (a := scratchBase + accWords + d)
      (by wram_omega) ⟨rfl, rfl⟩
  writeProd_ft := fun ht hd hv => rwkWriteProd_ft hc_lt hfr_s hdisj ht hd hv
  readClmul_ft := fun ht hu hv => rwkReadClmul_ft hc_lt hfr_h ht hu hv
  readSeed_ft := fun {t} coeffIdx {m} ⟨hfr, _, hseed⟩ hm => by
    have h2L0 : 2 * rHalf w₀ b b' = rLimbs w₀ b b' := rfl
    dsimp only [rwkHornerEnv, hpL0_mk, hpK_mk] at hm ⊢
    have hmul_lt : 2 * rHalf w₀ b b' * coeffIdx.val + m < k * rLimbs w₀ b b' := by
      calc rLimbs w₀ b b' * coeffIdx.val + m
          < rLimbs w₀ b b' * coeffIdx.val + rLimbs w₀ b b' := Nat.add_lt_add_left hm _
        _ = (coeffIdx.val + 1) * rLimbs w₀ b b' := by ring
        _ ≤ k * rLimbs w₀ b b' := Nat.mul_le_mul_right _ coeffIdx.isLt
    unfold rwkHornerOps rwkReadSeedLimb; dsimp only [rwkHornerEnv, hpL0_mk]
    have hR := Memory.FramedTriple.read (w := w) (S := ∅) (s := t)
      (a := hashBase + (1 + 2 * rHalf w₀ b b' * coeffIdx.val) + m)
      (by dsimp only [ReducedKWise.space, ReducedKWise.seedWords] at hfr_h; wram_omega [hmul_lt])
      (Q := fun r t' => r = t.mem _ ∧ t' = t) ⟨rfl, rfl⟩
    refine hR.mono le_rfl fun r t' ⟨hr, ht'⟩ => ⟨?_, ht'⟩
    rw [hr, show hashBase + (1 + 2 * rHalf w₀ b b' * coeffIdx.val) + m =
      hashBase + 1 + (m + rLimbs w₀ b b' * coeffIdx.val) by rw [h2L0]; ring]
    exact hseed.2 coeffIdx ⟨m, hm⟩
  zeroProd_ft := fun ht => rwkZeroProd_ft hfr_s hdisj ht

private theorem rwkSafe_rc {w w₀ b b' k hashBase scratchBase rVal u v : ℕ}
    {s₀ t : Memory.State} (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfit_fr : Fits w s₀.frontier) (hfr : t.frontier = s₀.frontier)
    (hu : u < 2 ^ rChunk w₀ b b') (hv : v < 2 ^ rChunk w₀ b b') :
    rwkSrc w (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal,
      (u <<< rChunk w₀ b b') + v) t := by
  dsimp only [rwkSrc, rwkHornerEnv, hpC_mk, hpP_mk, hpMaskP_mk, hpTwoC_mk, hpSeedWords_mk]
  obtain ⟨hidx_lt, _⟩ := clmul_limb_bounds le_rfl hu hv
  have hwIdx := shiftRight_lt_reducedTableWords (w := w) hidx_lt
  have hsh : (((u <<< rChunk w₀ b b') + v) &&& (2 ^ rPack w w₀ b b' - 1)) *
      (2 * rChunk w₀ b b') < w :=
    (Nat.mul_lt_mul_of_pos_right (Nat.and_two_pow_sub_one_lt _ _)
      (have := reducedChunkBits_pos (rStep w₀ b b'); by omega)).trans_le
      (two_pow_reducedPackShift_mul_le hc_lt.le)
  dsimp only [ReducedKWise.space] at hfr_h
  exact ⟨by wram_omega, by wram_omega, hsh.trans Nat.lt_two_pow_self, hsh⟩

private theorem rwkSafe_rs {w w₀ b b' k hashBase scratchBase rVal cIdx m : ℕ}
    {s₀ t : Memory.State}
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hfit_fr : Fits w s₀.frontier) (hfr : t.frontier = s₀.frontier)
    (hc : cIdx < k) (hm : m < 2 * rHalf w₀ b b') :
    rwkSrs w ((rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal, cIdx), m) t := by
  have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
  have h2L0 : 2 * rHalf w₀ b b' = rLimbs w₀ b b' := rfl
  dsimp only [rwkSrs, rwkHornerEnv, hpL0_mk, hpK_mk]
  have hmul_lt : 2 * rHalf w₀ b b' * cIdx + m < k * rLimbs w₀ b b' := by
    calc rLimbs w₀ b b' * cIdx + m
        < rLimbs w₀ b b' * cIdx + rLimbs w₀ b b' := Nat.add_lt_add_left hm _
      _ = (cIdx + 1) * rLimbs w₀ b b' := by ring
      _ ≤ k * rLimbs w₀ b b' := Nat.mul_le_mul_right _ hc
  dsimp only [ReducedKWise.space, ReducedKWise.seedWords] at hfr_h
  exact ⟨by wram_omega, by wram_omega [hmul_lt]⟩

private theorem rwkSafeBridge {w w₀ b b' k hashBase scratchBase rVal : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {s₀ : Memory.State}
    (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₀.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₀.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (hfit_fr : Fits w s₀.frontier)
    (hr_fit : Fits w rVal) (hr_lt : rVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b')) :
    HornerSafeBridge rwkHornerOps w (rStep w₀ b b')
      (Set.Ico scratchBase (scratchBase + scratchWords))
      (rwkHornerEnv (mkHashParams w w₀ b b' k) hashBase scratchBase rVal)
      (rwkContract (θ := θ) hc_lt hfr_h hfr_s hdisj hr_fit hr_lt)
      rwkSra rwkSwa rwkSrp rwkSwp rwkSrc rwkSrs rwkSz where
  hfit4 := by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    dsimp only [rwkHornerEnv, hpL0_mk]; wram_omega
  hfitK := by
    have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    dsimp only [rwkHornerEnv, hpK_mk, ReducedKWise.space, ReducedKWise.seedWords] at hfr_h ⊢
    wram_omega [Nat.le_mul_of_pos_right k (reducedLimbCount_pos (rStep w₀ b b'))]
  ra := fun _ m ⟨_, _, _⟩ hm => by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    dsimp only [rwkSra, rwkHornerEnv, hpL0_mk] at hm ⊢; wram_omega
  wa := fun _ m v ⟨_, _, _⟩ hm hv => by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    dsimp only [rwkSwa, rwkHornerEnv, hpL0_mk, hpC_mk] at hm hv ⊢
    exact ⟨by wram_omega, hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))⟩
  rp := fun _ d ⟨_, _, _⟩ hd => by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    dsimp only [rwkSrp, rwkHornerEnv, hpL0_mk] at hd ⊢; wram_omega
  wp := fun _ d v ⟨_, _, _⟩ hd hv => by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    have hL : rLimbs w₀ b b' ≤ 54 := reducedLimbCount_le _
    dsimp only [rwkSwp, rwkHornerEnv, hpL0_mk, hpC_mk] at hd hv ⊢
    exact ⟨by wram_omega, hv.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))⟩
  rc := fun _ _ _ ⟨hfr, _, _⟩ hu hv => rwkSafe_rc hc_lt hfr_h hfit_fr hfr hu hv
  rs := fun _ _ _ ⟨hfr, _, _⟩ hc hm => rwkSafe_rs hfr_h hfr_s hfit_fr hfr hc hm
  zp := fun _ ⟨_, _, _⟩ => by
    have hL0 : rHalf w₀ b b' ≤ 27 := reducedHalfLimbs_le _
    dsimp only [rwkSz, rwkHornerEnv, hpL0_mk]
    exact ⟨by wram_omega, by wram_omega⟩

/-- Post-head `RuntimeReducedKWise` Horner step body used by `hornerStepGenProg`. -/
def rwkHornerTail : (HashParams × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((hp, hashBase, scratchBase, rVal), j) => do
    let _ ← iterate zeroWordsStepProg (scratchBase + accWords) (4 * hpL0 hp) 0
    hornerStepBodyProg rwkHornerOps (rwkHornerEnv hp hashBase scratchBase rVal, j)

/-- Single Horner polynomial step subroutine (`RuntimeReducedKWise` API). -/
@[expose] def hornerStepGenProg : (HashParams × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((hp, hashBase, scratchBase, rVal), j) => do
    Memory.write (scratchBase + accWords) 0
    rwkHornerTail ((hp, hashBase, scratchBase, rVal), j)

private theorem hornerStepGenProg_eq (hp : HashParams) (hb sb rv j : ℕ) :
    hornerStepGenProg ((hp, hb, sb, rv), j) =
      hornerStepProg rwkHornerOps (rwkHornerEnv hp hb sb rv, j) := by
  dsimp only [hornerStepGenProg, rwkHornerTail, hornerStepProg, hornerStepBodyProg,
    rwkHornerOps, rwkZeroProd, rwkHornerEnv]
  simp only [bind_assoc, pure_bind]

/-- Precondition for `hornerStepGenProg`. -/
def HornerStepPre (w : ℕ) :
    (HashParams × ℕ × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((hp, hashBase, scratchBase, rVal), j), s =>
    ∃ w₀ b b' k, ∃ θ : ReducedPolySeed w₀ b b' k, ∃ accVal : ℕ,
      2 * rChunk w₀ b b' < w ∧ hp = mkHashParams w w₀ b b' k ∧
      hashBase + ReducedKWise.space w w₀ b b' k ≤ s.frontier ∧
      scratchBase + scratchWords ≤ s.frontier ∧
      (hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
        scratchBase + scratchWords ≤ hashBase) ∧
      ReducedKWise.TableRep hashBase w w₀ b b' k s.mem ∧
      ReducedKWise.SeedRep hashBase w₀ b b' k θ s.mem ∧
      j < k ∧ Fits w rVal ∧ rVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b') ∧
      accVal < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b') ∧
      (∀ m < rLimbs w₀ b b', s.mem (scratchBase + m) = getLimb (rChunk w₀ b b') accVal m)

/-- `RealizesBounded .exact` certificate for `hornerStepGenProg`. -/
theorem realizesBounded_hornerStepGen :
    RealizesBounded .exact hornerStepGenProg
      (WordEncoding.encode (α := (HashParams × ℕ × ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) HornerStepPre (fun _ _ => 0) := by
  have hBase := realizesBounded_hornerStepProg rwkHornerOps realizesBounded_rwkZeroProd
    realizesBounded_rwkReadAcc realizesBounded_rwkWriteAcc realizesBounded_rwkReadProd
    realizesBounded_rwkWriteProd realizesBounded_rwkReadClmul realizesBounded_rwkReadSeedLimb
  let ix : Fin 14 → Fin 23 := ![9, 10, 9, 16, 17, 21, 19, 1, 20, 14, 15, 11, 13, 22]
  have hRe := hBase.reindex (fun ((hp, hb, sb, rVal), j) => (rwkHornerEnv hp hb sb rVal, j))
    (WordEncoding.encode (α := (HashParams × ℕ × ℕ × ℕ) × ℕ)) ix fun ⟨⟨hp, hb, sb, rv⟩, j⟩ i => by
      fin_cases i <;> rfl
  have hCg := hRe.congr (p' := hornerStepGenProg) fun ⟨⟨hp, hb, sb, rv⟩, j⟩ =>
    (hornerStepGenProg_eq hp hb sb rv j).symm
  refine hCg.consequence (fun w ⟨⟨hp, hb, sb, rv⟩, j⟩ s _ hmem h => ?_) (fun _ _ => le_rfl)
  obtain ⟨w₀, b, b', k, θ, accVal, hc_lt, rfl, hfr_h, hfr_s, hdisj, htab, hseed, hj,
    hr_fit, hr_lt, hacc_lt, hacc⟩ := h
  refine ⟨rStep w₀ b b', Set.Ico sb (sb + scratchWords),
    rwkContract hc_lt hfr_h hfr_s hdisj hr_fit hr_lt,
    rwkSafeBridge hc_lt hfr_h hfr_s hdisj hmem.frontier_fits hr_fit hr_lt, accVal,
    (reducedLimbCount_mul_chunkBits _).symm ▸ hacc_lt, ⟨rfl, htab, hseed⟩, hj, hacc⟩

private theorem iter_hornerStepGen_eq (hp : HashParams) (hb sb rv n st₀ : ℕ) :
    iterate hornerStepGenProg (hp, hb, sb, rv) n st₀ =
      iterate (hornerStepProg rwkHornerOps) (rwkHornerEnv hp hb sb rv) n st₀ := by
  induction n generalizing st₀ with
  | zero => rfl
  | succ _ ih => dsimp only [iterate]; rw [hornerStepGenProg_eq, funext ih]

private theorem hornerLoop_outside_mem {w scratchBase a : ℕ} {s₁ : Memory.State}
    {prog : Memory.Prog ℕ}
    (hv : (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog))
    (hfr : ((Memory.spec 0).clientState s₁ prog).frontier = s₁.frontier)
    (hmod : Memory.Modifies (Set.Ico scratchBase (scratchBase + scratchWords)) s₁
      ((Memory.spec 0).clientState s₁ prog))
    (ha : a < scratchBase ∨ scratchBase + scratchWords ≤ a) :
    ((Memory.spec 0).clientState s₁ prog).mem a = s₁.mem a := by
  by_cases hlt : a < s₁.frontier
  · exact hmod.2 a hlt (by simp only [Set.mem_Ico]; omega)
  · have hfr' : ((Memory.spec w).clientState s₁ prog).frontier = s₁.frontier := by
      rw [clientState_width]; exact hfr
    rw [← clientState_width (w := w)]
    exact Memory.mem_clientState_of_frontier_le s₁ _ hv (hfr'.symm ▸ not_lt.mp hlt)

/-- `RuntimeReducedKWise` Horner loop specification matching `hornerStepGenProg`. -/
theorem hornerLoop_spec {w w₀ b b' k hashBase scratchBase : ℕ}
    {θ : ReducedPolySeed w₀ b b' k} {r : Fin (2 ^ min w₀ (3 * b))} {s₁ : Memory.State}
    (hw₀ : w₀ ≤ w) (hc_lt : 2 * rChunk w₀ b b' < w)
    (hfr_h : hashBase + ReducedKWise.space w w₀ b b' k ≤ s₁.frontier)
    (hfr_s : scratchBase + scratchWords ≤ s₁.frontier)
    (hdisj : hashBase + ReducedKWise.space w w₀ b b' k ≤ scratchBase ∨
      scratchBase + scratchWords ≤ hashBase)
    (htab₁ : ReducedKWise.TableRep hashBase w w₀ b b' k s₁.mem)
    (hseed₁ : ReducedKWise.SeedRep hashBase w₀ b b' k θ s₁.mem)
    (hz_mem : ∀ m < rLimbs w₀ b b', s₁.mem (scratchBase + m) = 0) :
    let hp := mkHashParams w w₀ b b' k
    let prog := iterate hornerStepGenProg (hp, hashBase, scratchBase, r.val) k 0
    let s₂ := (Memory.spec 0).clientState s₁ prog
    iterationSafe hornerStepGenProg HornerStepPre w (hp, hashBase, scratchBase, r.val) k 0 s₁ ∧
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
    memoryCost prog s₁ ≤
      (1 + 2 * rLimbs w₀ b b' + (1 + 5 * rLimbs w₀ b b') * rLimbs w₀ b b' +
        5 * rLimbs w₀ b b') * k ∧
    s₂.frontier = s₁.frontier ∧
    (∀ m < rLimbs w₀ b b', s₂.mem (scratchBase + m) =
      getLimb (rChunk w₀ b b')
        (trinomialPolyEval (rStep w₀ b b') k (2 ^ min w₀ (3 * b)) θ.2 r).val m) ∧
    (∀ a, (a < scratchBase ∨ scratchBase + scratchWords ≤ a) → s₂.mem a = s₁.mem a) := by
  have hr_fit : Fits w r.val := by wram_omega [r.isLt]
  have hr_lt : r.val < 2 ^ (rLimbs w₀ b b' * rChunk w₀ b b') := by
    rw [reducedLimbCount_mul_chunkBits]
    exact r.isLt.trans_le (two_pow_min_le_two_pow_reducedTrinomialDeg w₀ b b')
  let C := rwkContract (θ := θ) (s₀ := s₁) hc_lt hfr_h hfr_s hdisj hr_fit hr_lt
  obtain ⟨hsafe, hft⟩ := hornerLoopProg_framedTriple C
    (fun w' (_, j) s =>
      HornerStepPre w' ((mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val), j) s)
    rfl ⟨rfl, htab₁, hseed₁⟩ hz_mem
    fun j hj t accVal ⟨hfr_t, htab_t, hseed_t⟩ _ hacc_deg hacc_t =>
      ⟨w₀, b, b', k, θ, accVal, hc_lt, rfl, hfr_t.symm ▸ hfr_h, hfr_t.symm ▸ hfr_s, hdisj,
        htab_t, hseed_t, hj, hr_fit, hr_lt, (reducedLimbCount_mul_chunkBits _).symm ▸ hacc_deg,
        hacc_t⟩
  obtain ⟨hv, hcost, hmod, _, hfr', hacc'⟩ := framedTriple_iff_realization.mp hft
  have hiter_eq := iter_hornerStepGen_eq (mkHashParams w w₀ b b' k) hashBase scratchBase r.val k 0
  have hsafe' : iterationSafe hornerStepGenProg HornerStepPre w
      (mkHashParams w w₀ b b' k, hashBase, scratchBase, r.val) k 0 s₁ :=
    iterationSafe_comp hornerStepGenProg (hornerStepProg rwkHornerOps)
      (fun (hp, hb, sb, rv) => rwkHornerEnv hp hb sb rv)
      (fun ⟨⟨hp, hb, sb, rv⟩, j⟩ => hornerStepGenProg_eq hp hb sb rv j)
      HornerStepPre _ w _ _ _ _ (fun _ _ h => h) hsafe
  refine ⟨hsafe', hiter_eq ▸ hv, ?_, hiter_eq ▸ hfr', fun m hm => hiter_eq ▸ hacc' m hm,
    fun a ha => hornerLoop_outside_mem (hiter_eq ▸ hv) (hiter_eq ▸ hfr')
      (hiter_eq ▸ hmod) ha⟩
  rw [hiter_eq]
  simpa [C, rwkContract, HornerContract.stepCost, HornerContract.outerCost,
    HornerContract.innerCost, HornerContract.reduceCost, rwkHornerEnv, hpL0_mk, hpK_mk,
    show 2 * rHalf w₀ b b' = rLimbs w₀ b b' by rfl,
    show 4 * rHalf w₀ b b' = 2 * rLimbs w₀ b b' by dsimp only [reducedLimbCount]; ring]
    using hcost

end Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
