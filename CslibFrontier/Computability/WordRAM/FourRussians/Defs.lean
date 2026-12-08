/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Four-Russians Lookup-Table Predicates and Cap / Size Envelopes

Original formalization infrastructure adapting `[BenderFarachColtonKuszmaulKuszmaulLiu2022]`
(`arXiv:2111.00602v2`, Section 4.1, p. 24) to the Word-RAM hierarchy without `n`-padded
predicates or implicit `w = O(log n)` assumptions.

## Main definitions

* `Cslib.WordRAM.FourRussians.BitOp`: width-indexed pure bit operation `(k : ℕ) → Fin (2 ^ k) → ℕ`.
* `Cslib.WordRAM.FourRussians.prefixIndex`: zero-padding-free prefix-sentinel index `2 ^ k + x`.
* `Cslib.WordRAM.FourRussians.extendBitOps`, `Cslib.WordRAM.FourRussians.capBitOps`,
  `Cslib.WordRAM.FourRussians.baseHomExtendBitOps`,
  `Cslib.WordRAM.FourRussians.cappedSimulatesExtend`,
  `Cslib.WordRAM.FourRussians.cappedSimulatesCapped`: fixed-family `BitOp` basis extension and
  runtime input-width cap morphisms/simulations.
* `Cslib.WordRAM.FourRussians.CompatibleAt`, `Cslib.WordRAM.FourRussians.LookupTableCompatible`,
  `Cslib.WordRAM.FourRussians.packSmallConfig`: `n`-free single-exponent compatibility predicate
  and small-configuration packing adapter.
* `Cslib.WordRAM.FourRussians.LookupTableFriendly`,
  `Cslib.WordRAM.FourRussians.NonAdaptiveFriendly`: adaptive and 1-round parallel fixed-family
  sub-table reducibility predicates.

## Main results

* `Cslib.WordRAM.FourRussians.prefixIndex_pos`, `Cslib.WordRAM.FourRussians.prefixIndex_lt`,
  `Cslib.WordRAM.FourRussians.prefixIndex_injective`: bounds and injectivity of `prefixIndex`.
* `Cslib.WordRAM.FourRussians.lookupTableCompatible_iff_bounds`,
  `Cslib.WordRAM.FourRussians.LookupTableCompatible.of_exact`,
  `Cslib.WordRAM.FourRussians.LookupTableCompatible.of_polyTime`,
  `Cslib.WordRAM.FourRussians.LookupTableCompatible.of_smallConfig`: equivalence and
  constructors for `LookupTableCompatible`.
* `Cslib.WordRAM.FourRussians.NonAdaptiveFriendly.toLookupTableFriendly`: sequential lowering of
  1-round parallel queries into `LookupTableFriendly`.
* `Cslib.WordRAM.FourRussians.LookupTableCompatible.atCap`,
  `Cslib.WordRAM.FourRussians.LookupTableFriendly.atCap`: primary `n`-free `L`-capped bounds.
* `Cslib.WordRAM.FourRussians.LookupTableCompatible.atSize`,
  `Cslib.WordRAM.FourRussians.LookupTableCompatible.atSize_nat`,
  `Cslib.WordRAM.FourRussians.LookupTableFriendly.atSize`,
  `Cslib.WordRAM.FourRussians.LookupTableFriendly.atWordWidth`: thin `n`- and `w`-indexed
  corollaries.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and Mingmou Liu, *On the Optimal
  Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022]
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

/-! ## Width-indexed bit operations and prefix indexing -/

/-- Width-indexed bit operation taking an explicit bit width `k` and a `k`-bit argument
`Fin (2 ^ k)` without implicit zero-padding. -/
abbrev BitOp : Type := (k : ℕ) → Fin (2 ^ k) → ℕ

/-- Prefix-sentinel index `2 ^ k + x` mapping `(k, x)` for `x < 2 ^ k` into `[1, 2 ^ (k + 1))`. -/
@[expose] def prefixIndex (k x : ℕ) : ℕ := 2 ^ k + x

/-- Every prefix index is positive (leaving index `0` unused as a sentinel). -/
theorem prefixIndex_pos (k x : ℕ) : 0 < prefixIndex k x := by
  unfold prefixIndex
  positivity

/-- For `k ≤ kMax` and `x < 2 ^ k`, `prefixIndex k x` lies strictly below `2 ^ (kMax + 1)`. -/
theorem prefixIndex_lt {k x kMax : ℕ} (hk : k ≤ kMax) (hx : x < 2 ^ k) :
    prefixIndex k x < 2 ^ (kMax + 1) := by
  have h1 : prefixIndex k x < 2 ^ (k + 1) := by
    unfold prefixIndex
    rw [pow_succ']
    omega
  exact h1.trans_le (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hk 1))

/-- `prefixIndex` is injective on pairs `(k, x)` with `x < 2 ^ k`. -/
theorem prefixIndex_injective {k₁ k₂ x₁ x₂ : ℕ} (h₁ : x₁ < 2 ^ k₁) (h₂ : x₂ < 2 ^ k₂)
    (heq : prefixIndex k₁ x₁ = prefixIndex k₂ x₂) : k₁ = k₂ ∧ x₁ = x₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have ha : prefixIndex k₁ x₁ < 2 ^ (k₁ + 1) := by
        unfold prefixIndex
        rw [pow_succ']
        omega
      have hb : 2 ^ (k₁ + 1) ≤ prefixIndex k₂ x₂ :=
        (Nat.pow_le_pow_right two_pos hlt).trans (Nat.le_add_right _ _)
      omega
    · have ha : prefixIndex k₂ x₂ < 2 ^ (k₂ + 1) := by
        unfold prefixIndex
        rw [pow_succ']
        omega
      have hb : 2 ^ (k₂ + 1) ≤ prefixIndex k₁ x₁ :=
        (Nat.pow_le_pow_right two_pos hlt).trans (Nat.le_add_right _ _)
      omega
  subst hk
  unfold prefixIndex at heq
  exact ⟨rfl, by omega⟩

/-! ## Extending bases with a fixed finite family of bit operations -/

/-- Extend a basis `B` with `q` pure `BitOp` operations invoked with arguments `![k, x]`, optionally
capped to `k ≤ kMax` when `cap? = some kMax`. None of the added operations reads the word size. -/
@[expose] def extendBitOps (B : Basis) {q : ℕ} (ops : Fin q → BitOp)
    (cap? : Option ℕ := none) : Basis where
  Op := B.Op ⊕ Fin q
  Arity
    | .inl f => B.Arity f
    | .inr _ => 2
  ReadsWidth
    | .inl f => B.ReadsWidth f
    | .inr _ => False
  decReadsWidth f :=
    match f with
    | .inl g => inferInstanceAs (Decidable (B.ReadsWidth g))
    | .inr _ => isFalse id
  interp w
    | .inl f, a => B.interp w f a
    | .inr i, a =>
        if h : (cap?.all fun x => decide (a 0 ≤ x)) = true ∧ a 1 < 2 ^ a 0 then
          some (ops i (a 0) ⟨a 1, h.2⟩)
        else none
  interp_mono_of_not_readsWidth f hf {_ _} hw {_ _} h hv := by
    cases f with
    | inl g => exact B.interp_mono_of_not_readsWidth g hf hw h hv
    | inr _ => exact h

/-- Inclusion homomorphism from `B` into `extendBitOps B ops cap?`. -/
@[expose] def baseHomExtendBitOps (B : Basis) {q : ℕ} (ops : Fin q → BitOp)
    (cap? : Option ℕ := none) : B.Hom (extendBitOps B ops cap?) where
  toFun := Sum.inl
  arity_eq _ := rfl
  preserves _ _ _ := rfl
  readsWidth_of_map _ h := h

/-- Simulation from a capped extension `extendBitOps B ops (some kMax)` into the uncapped
extension `extendBitOps B ops none`. -/
def cappedSimulatesExtend (B : Basis) {q : ℕ} (ops : Fin q → BitOp) (kMax : ℕ) :
    (extendBitOps B ops (some kMax)).Simulates (extendBitOps B ops none) where
  toFun := id
  arity_eq _ := rfl
  eval_some w f args {v} h := by
    cases f with
    | inl g => exact h
    | inr i =>
      dsimp only [extendBitOps] at args
      change (if h : (decide (args 0 ≤ kMax) = true) ∧ args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v at h
      change (if h : (true = true) ∧ args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v
      split_ifs at h with c1
      split_ifs with c2
      · exact h
      · exact absurd ⟨rfl, c1.2⟩ c2
  readsWidth_of_map _ h := h

/-- Simulation enlarging the input-width cap `k₁ ≤ k₂` in `extendBitOps`. -/
def cappedSimulatesCapped (B : Basis) {q : ℕ} (ops : Fin q → BitOp) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (extendBitOps B ops (some k₁)).Simulates (extendBitOps B ops (some k₂)) where
  toFun := id
  arity_eq _ := rfl
  eval_some w f args {v} h := by
    cases f with
    | inl g => exact h
    | inr i =>
      dsimp only [extendBitOps] at args
      change (if h : (decide (args 0 ≤ k₁) = true) ∧ args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v at h
      change (if h : (decide (args 0 ≤ k₂) = true) ∧ args 1 < 2 ^ args 0 then
        some (ops i (args 0) ⟨args 1, h.2⟩) else none) = some v
      split_ifs at h with c1
      split_ifs with c2
      · exact h
      · exact absurd ⟨decide_eq_true ((decide_eq_true_eq.mp c1.1).trans hk), c1.2⟩ c2
  readsWidth_of_map _ h := h

private theorem code_map_comp_eq {I₁ I₂ I₃ C : Type} {f : I₁ → I₂} {g : I₂ → I₃}
    {h : I₁ → I₃} (hfg : ∀ o, g (f o) = h o) :
    ∀ c : Cslib.Program.Code I₁ C,
      Cslib.Program.Code.map g id (Cslib.Program.Code.map f id c) =
        Cslib.Program.Code.map h id c
  | .op o => congrArg Cslib.Program.Code.op (hfg o)
  | .skip => rfl
  | .seq _ _ =>
    congrArg₂ Cslib.Program.Code.seq (code_map_comp_eq hfg _) (code_map_comp_eq hfg _)
  | .branch _ _ _ =>
    congrArg₂ (Cslib.Program.Code.branch _) (code_map_comp_eq hfg _) (code_map_comp_eq hfg _)
  | .loop _ _ => congrArg (Cslib.Program.Code.loop _) (code_map_comp_eq hfg _)
  | .loopUntil _ _ => congrArg (Cslib.Program.Code.loopUntil _) (code_map_comp_eq hfg _)

/-- Enforce runtime cap `k ≤ kMax` on all `BitOp` calls of an uncapped structured program without
changing its instruction structure or size. -/
@[expose] def capBitOps {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ) :
    Code (extendBitOps B ops none) r → Code (extendBitOps B ops (some kMax)) r :=
  Cslib.Program.Code.map
    (Sum.map (fun
      | .const d v => .const d v
      | .copy d s => .copy d s
      | .alu f d args => .alu f d args
      | .load d a => .load d a
      | .store a s => .store a s) id) id

/-- `capBitOps` preserves program size. -/
theorem capBitOps_size {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ)
    (c : Code (extendBitOps B ops none) r) : (capBitOps kMax c).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

/-- `capBitOps` preserves register-only code. -/
theorem capBitOps_isRegOnly {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ)
    (c : Code (extendBitOps B ops none) r) :
    IsRegOnlyCode (capBitOps kMax c) ↔ IsRegOnlyCode c := by
  induction c with
  | op o =>
    simp only [capBitOps, Cslib.Program.Code.map, Sum.map]
    cases o <;> rfl
  | skip | rand => rfl
  | seq _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | loop _ _ ih | loopUntil _ _ ih => exact ih

/-- `capBitOps` preserves absence of word-width reads. -/
theorem capBitOps_not_readsWidth {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ)
    (c : Code (extendBitOps B ops none) r) :
    ¬(capBitOps kMax c).ReadsWidth ↔ ¬c.ReadsWidth := by
  have hr : (capBitOps kMax c).ReadsWidth ↔ c.ReadsWidth := by
    induction c with
    | op o =>
      simp only [capBitOps, Cslib.Program.Code.map, Sum.map]
      cases o <;> rfl
    | skip | rand => rfl
    | seq _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
    | branch _ _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
    | loop _ _ ih | loopUntil _ _ ih => exact ih
  exact not_congr hr

/-- Mapping `capBitOps kMax c` along `cappedSimulatesExtend` recovers `c`. -/
theorem capBitOps_mapSimulates {B : Basis} {q r : ℕ} {ops : Fin q → BitOp} (kMax : ℕ)
    (c : Code (extendBitOps B ops none) r) :
    (capBitOps kMax c).mapSimulates (cappedSimulatesExtend B ops kMax) = c := by
  dsimp only [capBitOps, Code.mapSimulates]
  have h1 : ∀ o : Op (extendBitOps B ops none) r ⊕ Fin r × Fin r,
      Sum.map (Op.mapSimulates (cappedSimulatesExtend B ops kMax)) id
        (Sum.map (fun
          | .const d v => .const d v
          | .copy d s => .copy d s
          | .alu f d args => .alu f d args
          | .load d a => .load d a
          | .store a s => .store a s) id o) = o := by
    rintro (o | _)
    · cases o <;> rfl
    · rfl
  exact (code_map_comp_eq h1 c).trans (Cslib.Program.Code.map_id c)

private theorem capBitOps_mapSimulates_capped {B : Basis} {q r : ℕ} {ops : Fin q → BitOp}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (c : Code (extendBitOps B ops none) r) :
    (capBitOps k₁ c).mapSimulates (cappedSimulatesCapped B ops hk) = capBitOps k₂ c := by
  dsimp only [capBitOps, Code.mapSimulates]
  refine code_map_comp_eq (fun o => ?_) c
  rcases o with o | _
  · cases o <;> rfl
  · rfl

/-! ## Single-exponent lookup-table compatibility -/

/-- `f` is lookup-table compatible at exponent `c` (`2 ≤ c`) if a fixed width-blind standard
Word-RAM program computes `f k x` at virtual width `c * (k + 1)` in at most `2 ^ (c * (k + 1))`
steps on `.init [k, x.val]`. -/
@[expose] def CompatibleAt (c : ℕ) (f : BitOp) : Prop :=
  2 ≤ c ∧ ∃ (r : ℕ) (p : Program .standard r), ¬p.ReadsWidth ∧
    ∀ k (x : Fin (2 ^ k)), ∃ t ≤ 2 ^ (c * (k + 1)),
      Executes (c * (k + 1)) p (.init [k, x.val]) (f k x) t

private theorem inputFits_pair_of_le {c k : ℕ} (hc : 2 ≤ c) (x : Fin (2 ^ k)) :
    InputFits (c * (k + 1)) [k, x.val] := by
  have h2le : 2 ≤ c * (k + 1) := by nlinarith
  have hlen : [k, x.val].length < 2 ^ (c * (k + 1)) := by
    have h4 : (4 : ℕ) ≤ 2 ^ (c * (k + 1)) := by
      simpa using Nat.pow_le_pow_right two_pos h2le
    change 2 < 2 ^ (c * (k + 1))
    omega
  refine ⟨hlen, fun v hv => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos (by nlinarith))
  · exact x.isLt.trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))

/-- Enlarging the exponent `c ≤ c'` preserves `CompatibleAt`. -/
theorem CompatibleAt.mono {c c' : ℕ} {f : BitOp} (hf : CompatibleAt c f) (hc : c ≤ c') :
    CompatibleAt c' f := by
  refine ⟨hf.1.trans hc, ?_⟩
  obtain ⟨r, p, hnw, hrun⟩ := hf.2
  refine ⟨r, p, hnw, fun k x => ?_⟩
  obtain ⟨t, ht, hex⟩ := hrun k x
  have hw : c * (k + 1) ≤ c' * (k + 1) := Nat.mul_le_mul_right (k + 1) hc
  exact ⟨t, ht.trans (Nat.pow_le_pow_right two_pos hw), hex.mono_width hnw hw⟩

/-- Any operation compatible at exponent `c` outputs values strictly below `2 ^ (c * (k + 1))`. -/
theorem CompatibleAt.output_lt {c : ℕ} {f : BitOp} (hf : CompatibleAt c f)
    (k : ℕ) (x : Fin (2 ^ k)) : f k x < 2 ^ (c * (k + 1)) := by
  obtain ⟨r, p, _, hrun⟩ := hf.2
  obtain ⟨t, _, hex⟩ := hrun k x
  exact hex.fits_init (inputFits_pair_of_le hf.1 x)

/-- `f` is lookup-table compatible if it is `CompatibleAt c f` for some `c`. -/
@[expose] def LookupTableCompatible (f : BitOp) : Prop := ∃ c, CompatibleAt c f

/-- A lookup-table compatible operation admits a fixed exponent bounding all outputs below
`2 ^ (c * (k + 1))`. -/
theorem LookupTableCompatible.output_lt {f : BitOp} (hf : LookupTableCompatible f) :
    ∃ c, CompatibleAt c f ∧ ∀ k (x : Fin (2 ^ k)), f k x < 2 ^ (c * (k + 1)) :=
  let ⟨c, hc⟩ := hf
  ⟨c, hc, hc.output_lt⟩

/-- Equivalence between `LookupTableCompatible` and decoupled output/time/width bounds `(a, c, d)`.
-/
theorem lookupTableCompatible_iff_bounds {f : BitOp} :
    LookupTableCompatible f ↔
      ∃ (a c d r : ℕ) (p : Program .standard r), 2 ≤ d ∧ ¬p.ReadsWidth ∧
        ∀ k (x : Fin (2 ^ k)), f k x < 2 ^ (a * (k + 1)) ∧
          ∃ t ≤ 2 ^ (c * (k + 1)),
            Executes (d * (k + 1)) p (.init [k, x.val]) (f k x) t := by
  constructor
  · rintro ⟨c, hc, r, p, hnw, hrun⟩
    exact ⟨c, c, c, r, p, hc, hnw, fun k x =>
      ⟨CompatibleAt.output_lt ⟨hc, r, p, hnw, hrun⟩ k x, hrun k x⟩⟩
  · rintro ⟨_, c₀, d, r, p, hd, hnw, hrun⟩
    refine ⟨max c₀ d, le_trans hd (le_max_right _ _), r, p, hnw, fun k x => ?_⟩
    obtain ⟨_, t, ht, hex⟩ := hrun k x
    exact ⟨t, ht.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left _ _))),
      hex.mono_width hnw (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

/-- Build `LookupTableCompatible` from a structured `Code .exact` program running in at most
`2 ^ (c * (k + 1)) - 1` steps. -/
theorem LookupTableCompatible.of_exact {f : BitOp} {c r : ℕ} (p : Code .exact r)
    (out : Fin r) (hc : 2 ≤ c) (hnw : ¬p.ReadsWidth)
    (he : ∀ k (x : Fin (2 ^ k)),
      ∃ y, ExecWithin (c * (k + 1)) p (.init [k, x.val]) y (2 ^ (c * (k + 1)) - 1) ∧
        y.regs out = f k x) : LookupTableCompatible f := by
  let p' : Code .standard r := p.mapSimulates .exactStandard
  have hnw' : ¬p'.ReadsWidth := fun h => hnw (Code.readsWidth_of_mapSimulates .exactStandard h)
  refine ⟨c, hc, r, p'.program out, Code.not_readsWidth_program hnw' out, fun k x => ?_⟩
  obtain ⟨y, ⟨n, hn, hex⟩, hreg⟩ := he k x
  refine ⟨n + 1, ?_, hreg ▸ (hex.mapSimulates .exactStandard).executes out⟩
  have hpos : 0 < 2 ^ (c * (k + 1)) := Nat.two_pow_pos _
  omega

/-- Build `LookupTableCompatible` from any polynomially time-bounded width-blind standard
program. -/
theorem LookupTableCompatible.of_polyTime {f : BitOp} {T : ℕ → ℕ}
    (hT : PolynomiallyBounded T) {d r : ℕ} (p : Program .standard r)
    (hd : 2 ≤ d) (hnw : ¬p.ReadsWidth)
    (he : ∀ k (x : Fin (2 ^ k)),
      ∃ t ≤ T k, Executes (d * (k + 1)) p (.init [k, x.val]) (f k x) t) :
    LookupTableCompatible f := by
  obtain ⟨c₀, deg, hpoly⟩ := polynomiallyBounded_iff_le.mp hT
  let c := max d (c₀ + deg)
  refine ⟨c, hd.trans (le_max_left _ _), r, p, hnw, fun k x => ?_⟩
  obtain ⟨t, ht, hex⟩ := he k x
  have hc0 : c₀ ≤ 2 ^ c₀ := Nat.lt_two_pow_self.le
  have hk1 : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
  have hpow : T k ≤ 2 ^ (c * (k + 1)) := calc
    T k ≤ c₀ * (k + 1) ^ deg := hpoly k
    _ ≤ 2 ^ c₀ * (2 ^ (k + 1)) ^ deg := Nat.mul_le_mul hc0 (Nat.pow_le_pow_left hk1 deg)
    _ = 2 ^ (c₀ + deg * (k + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_comm]
    _ ≤ 2 ^ (c * (k + 1)) := Nat.pow_le_pow_right two_pos (by
      have h1 : c₀ ≤ c₀ * (k + 1) := Nat.le_mul_of_pos_right c₀ (Nat.succ_pos k)
      have h2 : c₀ + deg ≤ c := le_max_right _ _
      nlinarith)
  exact ⟨t, ht.trans hpow, hex.mono_width hnw (Nat.mul_le_mul_right _ (le_max_left _ _))⟩

/-! ## Small-configuration packing (`packSmallConfig`) -/

/-- Pack `(b, cfg, x)` into a single `BitOp` input using `l = Nat.clog 2 (k' + 1)` low bits to
encode `b`, the next `b` bits for `cfg : Fin (2 ^ b)`, and the upper `k' - l - b` bits for
`x : Fin (2 ^ (k' - l - b))`. Out-of-range encodings return `0`. -/
@[expose] def packSmallConfig (f : (b k : ℕ) → Fin (2 ^ b) → Fin (2 ^ k) → ℕ) : BitOp :=
  fun k' z =>
    let l := Nat.clog 2 (k' + 1)
    let b := z.val % 2 ^ l
    if h : l + b ≤ k' then
      f b (k' - l - b)
        ⟨(z.val / 2 ^ l) % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
        ⟨z.val / 2 ^ (l + b), (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
          rw [← pow_add, show k' - l - b + (l + b) = k' by omega]
          exact z.isLt)⟩
    else 0

private def scSetupCode (r : ℕ) : Code .standard (r + 13) :=
  let rK : Fin (r + 13) := Fin.natAdd r 0
  let rZ : Fin (r + 13) := Fin.natAdd r 1
  let rL : Fin (r + 13) := Fin.natAdd r 2
  let rPow : Fin (r + 13) := Fin.natAdd r 3
  let rB : Fin (r + 13) := Fin.natAdd r 4
  let rLB : Fin (r + 13) := Fin.natAdd r 5
  let rTmp : Fin (r + 13) := Fin.natAdd r 11
  let loadInputs :=
    Code.seq (.op (.const rTmp 1))
      (.seq (.op (.load rK rTmp))
        (.seq (.op (.const rTmp 2)) (.op (.load rZ rTmp))))
  let computeL :=
    Code.seq (.op (.const rL 0))
      (.seq (.op (.const rPow 1))
        (.seq (.op (Op.bin .add rTmp rK rPow))
          (.loop (.lt rPow rTmp)
            (.seq (.op (Op.bin .add rPow rPow rPow))
              (.seq (.op (.const rLB 1))
                (.op (Op.bin .add rL rL rLB)))))))
  let computeBLB :=
    Code.seq (.op (Op.bin .mod rB rZ rPow))
      (.op (Op.bin .add rLB rL rB))
  Code.seq loadInputs (Code.seq computeL computeBLB)

private def scStoreInitCode (r : ℕ) : Code .standard (r + 13) :=
  let rB : Fin (r + 13) := Fin.natAdd r 4
  let rKrem : Fin (r + 13) := Fin.natAdd r 6
  let rCfg : Fin (r + 13) := Fin.natAdd r 9
  let rX : Fin (r + 13) := Fin.natAdd r 10
  let rTmp : Fin (r + 13) := Fin.natAdd r 11
  let rOut : Fin (r + 13) := Fin.natAdd r 12
  .seq (.op (.const rTmp 0))
    (.seq (.op (.const rOut 4))
      (.seq (.op (.store rTmp rOut))
        (.seq (.op (.const rTmp 1))
          (.seq (.op (.store rTmp rB))
            (.seq (.op (.const rTmp 2))
              (.seq (.op (.store rTmp rKrem))
                (.seq (.op (.const rTmp 3))
                  (.seq (.op (.store rTmp rCfg))
                    (.seq (.op (.const rTmp 4))
                      (.op (.store rTmp rX)))))))))))

private def scActiveCode {r : ℕ} (p : Code .standard r) (out : Fin r) :
    Code .standard (r + 13) :=
  let rK : Fin (r + 13) := Fin.natAdd r 0
  let rZ : Fin (r + 13) := Fin.natAdd r 1
  let rL : Fin (r + 13) := Fin.natAdd r 2
  let rB : Fin (r + 13) := Fin.natAdd r 4
  let rLB : Fin (r + 13) := Fin.natAdd r 5
  let rKrem : Fin (r + 13) := Fin.natAdd r 6
  let rPowB : Fin (r + 13) := Fin.natAdd r 7
  let rCfg : Fin (r + 13) := Fin.natAdd r 9
  let rX : Fin (r + 13) := Fin.natAdd r 10
  let rTmp : Fin (r + 13) := Fin.natAdd r 11
  let rOut : Fin (r + 13) := Fin.natAdd r 12
  let prepArgs :=
    Code.seq (.op (Op.bin .sub rKrem rK rLB))
      (.seq (.op (.const rTmp 1))
        (.seq (.op (Op.bin .shiftLeft rPowB rTmp rB))
          (.seq (.op (Op.bin .shiftRight rCfg rZ rL))
            (.seq (.op (Op.bin .mod rCfg rCfg rPowB))
              (.op (Op.bin .shiftRight rX rZ rLB))))))
  .seq prepArgs (.seq (scStoreInitCode r)
    (.seq (p.rename (Fin.castAdd 13)) (.op (.copy rOut (Fin.castAdd 13 out)))))

private def smallConfigCode {r : ℕ} (p : Code .standard r) (out : Fin r) :
    Code .standard (r + 13) :=
  let rK : Fin (r + 13) := Fin.natAdd r 0
  let rLB : Fin (r + 13) := Fin.natAdd r 5
  let rOut : Fin (r + 13) := Fin.natAdd r 12
  .seq (scSetupCode r) (.branch (.lt rK rLB) (.op (.const rOut 0)) (scActiveCode p out))

private theorem smallConfigCode_not_readsWidth {r : ℕ} {p : Code .standard r} {out : Fin r}
    (hp : ¬p.ReadsWidth) : ¬(smallConfigCode p out).ReadsWidth := by
  have h1 : ¬(scSetupCode r).ReadsWidth := by
    simp [scSetupCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin]
  have h2 : ¬(scStoreInitCode r).ReadsWidth := by
    simp [scStoreInitCode, Code.ReadsWidth, Op.ReadsWidth]
  have h3 : ¬(p.rename (Fin.castAdd 13)).ReadsWidth := by
    simpa [Code.readsWidth_rename] using hp
  have h4 : ¬(scActiveCode p out).ReadsWidth := by
    simp [scActiveCode, h2, h3, Code.ReadsWidth, Op.ReadsWidth, Op.bin]
  simp [smallConfigCode, h1, h4, Code.ReadsWidth, Op.ReadsWidth]

private theorem sc_clog_loop_exec {r k' W : ℕ} (hw : 2 * (k' + 1) < 2 ^ W) :
    ∀ m ≤ Nat.clog 2 (k' + 1), ∀ x : Data (r + 13),
      x.regs (Fin.natAdd r 3) = 2 ^ (Nat.clog 2 (k' + 1) - m) →
      x.regs (Fin.natAdd r 2) = Nat.clog 2 (k' + 1) - m →
      x.regs (Fin.natAdd r 11) = k' + 1 →
      ∃ y, ExecWithin W (.loop (.lt (Fin.natAdd r 3) (Fin.natAdd r 11))
        (.seq (.op (Op.bin .add (Fin.natAdd r 3) (Fin.natAdd r 3) (Fin.natAdd r 3)))
          (.seq (.op (.const (Fin.natAdd r 5) 1))
            (.op (Op.bin .add (Fin.natAdd r 2) (Fin.natAdd r 2) (Fin.natAdd r 5))))))
        x y (5 * m + 2) ∧
        y.regs (Fin.natAdd r 2) = Nat.clog 2 (k' + 1) ∧
        y.regs (Fin.natAdd r 3) = 2 ^ Nat.clog 2 (k' + 1) ∧
        y.mem = x.mem ∧
        (∀ i : Fin (r + 13), i ≠ Fin.natAdd r 2 → i ≠ Fin.natAdd r 3 →
          i ≠ Fin.natAdd r 5 → y.regs i = x.regs i) := by
  intro m hm x hpow hl htmp
  induction m generalizing x with
  | zero =>
    have hnot : ¬Cond.Holds (.lt (Fin.natAdd r 3) (Fin.natAdd r 11)) x := by
      simp only [Cond.Holds, not_lt, hpow, htmp, Nat.sub_zero]
      exact Nat.le_pow_clog Nat.one_lt_two (k' + 1)
    exact ⟨x, ExecWithin.loop_exit hnot, by simpa using hl, by simpa using hpow, rfl,
      fun _ _ _ _ => rfl⟩
  | succ m ih =>
    set j := Nat.clog 2 (k' + 1) - (m + 1)
    have hlt_j : j < Nat.clog 2 (k' + 1) := by omega
    have hpow_lt : 2 ^ j < k' + 1 := by
      by_contra hle
      simp only [not_lt, ← Nat.clog_le_iff_le_pow Nat.one_lt_two] at hle
      omega
    have hcond : Cond.Holds (.lt (Fin.natAdd r 3) (Fin.natAdd r 11)) x := by
      simpa [Cond.Holds, hpow, htmp] using hpow_lt
    have h2j : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by
      rw [pow_succ']
      omega
    have h2j_le : 2 ^ (j + 1) ≤ 2 * (k' + 1) := by
      rw [← h2j]
      omega
    have hfit2 : Fits W (2 ^ j + 2 ^ j) := by
      rw [h2j]
      exact h2j_le.trans_lt hw
    have hfit1 : Fits W (1 : ℕ) := (by omega : 1 < 2 * (k' + 1)).trans hw
    have hfitL : Fits W (j + 1) := (Nat.lt_two_pow_self.le.trans h2j_le).trans_lt hw
    refine WP.exists_execWithin (WP.loop_iter hcond ?_)
    wram_exec [hpow, hl]
    let x3 := ((x.set (Fin.natAdd r 3) (2 ^ j + 2 ^ j)).set (Fin.natAdd r 5) 1).set
      (Fin.natAdd r 2) (j + 1)
    have hpow3 : x3.regs (Fin.natAdd r 3) = 2 ^ (Nat.clog 2 (k' + 1) - m) := by
      rw [show Nat.clog 2 (k' + 1) - m = j + 1 by omega, ← h2j]
      wram_simp [x3]
    have hl3 : x3.regs (Fin.natAdd r 2) = Nat.clog 2 (k' + 1) - m := by
      rw [show Nat.clog 2 (k' + 1) - m = j + 1 by omega]
      wram_simp [x3]
    have htmp3 : x3.regs (Fin.natAdd r 11) = k' + 1 := by
      wram_simp [x3, htmp]
    obtain ⟨y, hy, hy2, hy3, hym, hyr⟩ := ih (by omega) x3 hpow3 hl3 htmp3
    refine WP.of_execWithin hy ?_
    refine ⟨by omega, hy2, hy3, hym, fun i hi2 hi3 hi5 => ?_⟩
    rw [hyr i hi2 hi3 hi5]
    wram_simp [x3, hi2, hi3, hi5]

private theorem scSetup_exec {r k' W : ℕ} {z : Fin (2 ^ k')}
    (hw6 : 6 ≤ W) (hk' : 2 * (k' + 1) < 2 ^ W) (_hz : z.val < 2 ^ W) :
    let l := Nat.clog 2 (k' + 1)
    let b := z.val % 2 ^ l
    ∃ y, ExecWithin W (scSetupCode r) (.init [k', z.val]) y (5 * l + 12) ∧
      y.regs (Fin.natAdd r 0) = k' ∧ y.regs (Fin.natAdd r 1) = z.val ∧
      y.regs (Fin.natAdd r 2) = l ∧ y.regs (Fin.natAdd r 3) = 2 ^ l ∧
      y.regs (Fin.natAdd r 4) = b ∧ y.regs (Fin.natAdd r 5) = l + b ∧
      y.mem = (Data.init [k', z.val] : Data (r + 13)).mem ∧
      ∀ j : Fin r, y.regs (Fin.castAdd 13 j) = 0 := by
  intro l b
  have hk_fit : Fits W k' := (by omega : k' < 2 * (k' + 1)).trans hk'
  have h1_fit : Fits W (1 : ℕ) := (by omega : 1 < 2 ^ W)
  have h2_fit : Fits W (2 : ℕ) := (by omega : 2 < 2 ^ W)
  have hk1_fit : Fits W (k' + 1) := (by omega : k' + 1 < 2 * (k' + 1)).trans hk'
  have hb_fit : Fits W b :=
    (Nat.mod_lt _ (Nat.two_pow_pos l)).trans
      ((Nat.pow_clog_lt_mul Nat.one_lt_two (Nat.succ_ne_zero k')).trans hk')
  have hlb_fit : Fits W (l + b) := by
    have hl_lt_W : l < W := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      ((Nat.pow_clog_lt_mul Nat.one_lt_two (Nat.succ_ne_zero k')).trans hk')
    have hw_pow : W ≤ 2 ^ (W - 1) := by
      have hm : ∀ m, m + 6 ≤ 2 ^ (m + 5) := fun m => by
        induction m with
        | zero => decide
        | succ m ih =>
          rw [show m + 1 + 5 = (m + 5) + 1 by omega, pow_succ']
          omega
      have hm' := hm (W - 6)
      rw [show W - 6 + 5 = W - 1 by omega] at hm'
      omega
    have h2l : 2 ^ l ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right two_pos (by omega)
    have h2W : 2 ^ W = 2 * 2 ^ (W - 1) := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
    have hb2 : b < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
    change l + b < 2 ^ W
    omega
  have hm1 : (Data.init [k', z.val] : Data (r + 13)).mem 1 = k' := rfl
  have hm2 : (Data.init [k', z.val] : Data (r + 13)).mem 2 = z.val := rfl
  wram_exec [scSetupCode, hm1, hm2, Data.init_regs, Nat.add_zero]
  refine WP.name fun x₂ hx₂ => ?_
  obtain ⟨yL, hyL, hy2, hy3, hym, hyr⟩ := sc_clog_loop_exec hk' l le_rfl x₂
    (by simp [hx₂, Data.set, Fin.ext_iff, l]) (by simp [hx₂, Data.set, Fin.ext_iff, l])
    (by simp [hx₂, Data.set])
  refine WP.of_execWithin hyL ?_
  have h0L : yL.regs (Fin.natAdd r 0) = k' :=
    (hyr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans
      (by simp [hx₂, Data.set, Fin.ext_iff])
  have h1L : yL.regs (Fin.natAdd r 1) = z.val :=
    (hyr _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).trans
      (by simp [hx₂, Data.set, Fin.ext_iff])
  wram_exec [h1L, hy3, hy2]
  refine ⟨by simp [Data.set, Fin.ext_iff, h0L], by simp [Data.set, Fin.ext_iff, h1L],
    by simp [Data.set, Fin.ext_iff, hy2, l], by simp [Data.set, Fin.ext_iff, hy3, l],
    by simp [Data.set, Fin.ext_iff, b, l], by simp [Data.set, b, l], by simp [hx₂, Data.set, hym],
    fun j => ?_⟩
  have hne : ∀ a : Fin 13, Fin.castAdd 13 j ≠ Fin.natAdd r a := fun a h => by
    have hv := congrArg Fin.val h
    simp at hv
    omega
  simp only [Data.set, Function.update_of_ne (hne 5), Function.update_of_ne (hne 4)]
  refine (hyr _ (hne 2) (hne 3) (hne 5)).trans ?_
  simp [hx₂, Data.set, Function.update_of_ne (hne 11), Function.update_of_ne (hne 3),
    Function.update_of_ne (hne 2), Function.update_of_ne (hne 1),
    Function.update_of_ne (hne 0), Data.init_regs]

private theorem scStoreInit_exec {r b k cfg xval W : ℕ} (hw6 : 6 ≤ W)
    (_hb : b < 2 ^ W) (_hk : k < 2 ^ W) (_hcfg : cfg < 2 ^ W) (_hx : xval < 2 ^ W)
    {d : Data (r + 13)} (hd0 : ∀ a : ℕ, 5 ≤ a → d.mem a = 0)
    (hB : d.regs (Fin.natAdd r 4) = b) (hK : d.regs (Fin.natAdd r 6) = k)
    (hC : d.regs (Fin.natAdd r 9) = cfg) (hX : d.regs (Fin.natAdd r 10) = xval)
    (hr : ∀ j : Fin r, d.regs (Fin.castAdd 13 j) = 0) :
    ∃ y, ExecWithin W (scStoreInitCode r) d y 11 ∧
      y.comap (Fin.castAdd 13) = (Data.init [b, k, cfg, xval] : Data r) := by
  have hf (m : ℕ) (hm : m ≤ 4) : Fits W m :=
    (by omega : m < 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos hw6)
  wram_exec [scStoreInitCode, hB, hK, hC, hX, hf 0 (by omega), hf 1 (by omega),
    hf 2 (by omega), hf 3 (by omega), hf 4 (by omega)]
  ext i
  · simp [Data.comap, Data.write, Data.set, Fin.ext_iff, hr i,
      show ∀ m : ℕ, i.val ≠ r + m by omega]
  · rcases i with _ | _ | _ | _ | _ | i
    · simp [Data.comap, Data.write, Data.set]
    · simp [Data.comap, Data.write, Data.set]
    · simp [Data.comap, Data.write, Data.set]
    · simp [Data.comap, Data.write, Data.set]
    · simp [Data.comap, Data.write, Data.set]
    · simp only [Data.comap_mem, Data.write_mem, Data.set_mem, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, Function.update_of_ne, Nat.add_eq_right, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, and_self, Data.init_mem_succ, List.getD_eq_getElem?_getD,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, add_lt_iff_neg_right,
        not_lt_zero, getElem?_neg, Option.getD_none]
      exact hd0 _ (by omega)

private theorem scActive_exec {f : (b k : ℕ) → Fin (2 ^ b) → Fin (2 ^ k) → ℕ}
    {c r k' W : ℕ} {z : Fin (2 ^ k')} {p : Code .standard r} {out : Fin r}
    (hc : 2 ≤ c) (hnw : ¬p.ReadsWidth) (hw : max (c * (k' + 1)) 6 ≤ W)
    (he : ∀ b k (cfg : Fin (2 ^ b)) (x : Fin (2 ^ k)),
      ∃ y, ExecWithin (c * (b + k + 1)) p (.init [b, k, cfg.val, x.val]) y
        (2 ^ (c * (b + k + 1)) - 1) ∧ y.regs out = f b k cfg x)
    (hlb : Nat.clog 2 (k' + 1) + z.val % 2 ^ Nat.clog 2 (k' + 1) ≤ k')
    {d : Data (r + 13)} (hK : d.regs (Fin.natAdd r 0) = k')
    (hZ : d.regs (Fin.natAdd r 1) = z.val) (hL : d.regs (Fin.natAdd r 2) = Nat.clog 2 (k' + 1))
    (hB : d.regs (Fin.natAdd r 4) = z.val % 2 ^ Nat.clog 2 (k' + 1))
    (hLB : d.regs (Fin.natAdd r 5) = Nat.clog 2 (k' + 1) + z.val % 2 ^ Nat.clog 2 (k' + 1))
    (hd0 : ∀ a : ℕ, 5 ≤ a → d.mem a = 0) (hr : ∀ j : Fin r, d.regs (Fin.castAdd 13 j) = 0) :
    ∃ y, ExecWithin W (scActiveCode p out) d y (2 ^ (c * (k' + 1)) + 17) ∧
      y.regs (Fin.natAdd r 12) = packSmallConfig f k' z := by
  set l := Nat.clog 2 (k' + 1)
  set b := z.val % 2 ^ l
  set k := k' - l - b
  set cfgVal := (z.val / 2 ^ l) % 2 ^ b
  set xVal := z.val / 2 ^ (l + b)
  change l + b ≤ k' at hlb
  have h2k' : 2 ^ k' < 2 ^ W := Nat.pow_lt_pow_right Nat.one_lt_two
    ((by nlinarith : k' < c * (k' + 1)).trans_le (hw.trans' (le_max_left _ _)))
  have hpowB_fit : Fits W (2 ^ b) :=
    (Nat.pow_le_pow_right two_pos (by omega : b ≤ k')).trans_lt h2k'
  have hkrem_fit : Fits W k :=
    (by omega : k ≤ k').trans_lt (Nat.lt_two_pow_self.trans h2k')
  have h1_fit : Fits W (1 : ℕ) := (by omega : 1 < 2 ^ W)
  have hcfg_fit : Fits W cfgVal := (Nat.mod_lt _ (Nat.two_pow_pos b)).trans
    ((Nat.pow_le_pow_right two_pos (by omega : b ≤ k')).trans_lt h2k')
  have hx_fit : Fits W xVal := (Nat.div_le_self _ _).trans_lt (z.isLt.trans h2k')
  wram_exec [scActiveCode, hK, hZ, hL, hB, hLB, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow,
    show k' - (l + b) = k by omega, cfgVal, xVal]
  refine WP.name fun d₁ hd₁ => ?_
  obtain ⟨d₂, hst, hcomap⟩ := scStoreInit_exec (d := d₁) (hw.trans' (le_max_right _ _))
    (Nat.lt_two_pow_self.trans ((Nat.pow_le_pow_right two_pos (by omega : b ≤ k')).trans_lt h2k'))
    hkrem_fit hcfg_fit hx_fit (fun a ha => by simpa [hd₁, Data.set] using hd0 a ha)
    (by simp [hd₁, Data.set, Fin.ext_iff, hB]) (by simp [hd₁, Data.set, Fin.ext_iff])
    (by simp [hd₁, Data.set, Fin.ext_iff, cfgVal]) (by simp [hd₁, Data.set, xVal])
    (fun j => by simp [hd₁, Data.set, Fin.ext_iff, hr j, show ∀ m : ℕ, j.val ≠ r + m by omega])
  refine WP.of_execWithin hst ?_
  have hp_cfg : cfgVal < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  have hp_x : xVal < 2 ^ k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by
    rw [← pow_add, show k + (l + b) = k' by omega]
    exact z.isLt)
  obtain ⟨yp, hyp, hyreg⟩ := he b k ⟨cfgVal, hp_cfg⟩ ⟨xVal, hp_x⟩
  have hbk_le : c * (b + k + 1) ≤ W :=
    (Nat.mul_le_mul_left c (by omega : b + k + 1 ≤ k' + 1)).trans (hw.trans' (le_max_left _ _))
  have hyp' : ExecWithin W p (d₂.comap (Fin.castAdd 13)) yp (2 ^ (c * (k' + 1)) - 1) :=
    hcomap ▸ (hyp.mono_width hnw hbk_le).mono (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left c (by omega : b + k + 1 ≤ k' + 1))) 1)
  have hinj : Function.Injective (Fin.castAdd 13 : Fin r → Fin (r + 13)) := fun i j h =>
    Fin.ext (by simpa [Fin.ext_iff] using h)
  refine WP.seq (WP.of_execWithin (hyp'.rename hinj) ?_)
  wram_exec [Data.extend, hinj.extend_apply]
  have hpow_pos : 1 ≤ 2 ^ (c * (k' + 1)) := Nat.two_pow_pos _
  refine ⟨by omega, ?_⟩
  wram_simp
  simp [packSmallConfig, l, b, hlb, k, cfgVal, xVal, ← hyreg]

private theorem sc_time_pow6_le (k' : ℕ) : 5 * (k' + 1) + 31 ≤ 2 ^ (6 * (k' + 1)) := by
  have h6 : ∀ m, 64 * (m + 1) ≤ 2 ^ (6 * (m + 1)) := fun m => by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 6 * (m + 1 + 1) = 6 * (m + 1) + 6 by omega, pow_add, show 2 ^ 6 = 64 by decide]
      exact (by omega : 64 * (m + 1 + 1) ≤ 64 * (64 * (m + 1))).trans
        ((Nat.mul_le_mul_left 64 ih).trans_eq (by ring))
  exact (by omega : 5 * (k' + 1) + 31 ≤ 64 * (k' + 1)).trans (h6 k')

/-- Lift a program operating on unpacked `(b, k, cfg, x)` in `c * (b + k + 1)` bits and
`2 ^ (c * (b + k + 1)) - 1` steps to `LookupTableCompatible (packSmallConfig f)`. -/
theorem LookupTableCompatible.of_smallConfig
    {f : (b k : ℕ) → Fin (2 ^ b) → Fin (2 ^ k) → ℕ} {c r : ℕ} (p : Code .standard r)
    (out : Fin r) (hc : 2 ≤ c) (hnw : ¬p.ReadsWidth)
    (he : ∀ b k (cfg : Fin (2 ^ b)) (x : Fin (2 ^ k)),
      ∃ y, ExecWithin (c * (b + k + 1)) p (.init [b, k, cfg.val, x.val]) y
        (2 ^ (c * (b + k + 1)) - 1) ∧ y.regs out = f b k cfg x) :
    LookupTableCompatible (packSmallConfig f) := by
  let c' := max c 6 + 1
  have hc' : 2 ≤ c' := by omega
  have hc7 : 7 ≤ c' := by omega
  refine ⟨c', hc', r + 13, (smallConfigCode p out).program (Fin.natAdd r 12),
    Code.not_readsWidth_program (smallConfigCode_not_readsWidth hnw) _, fun k' z => ?_⟩
  have hW_ge : max (c * (k' + 1)) 6 ≤ c' * (k' + 1) :=
    max_le (Nat.mul_le_mul_right _ (by omega)) (by nlinarith)
  have hk'_2 : 2 * (k' + 1) < 2 ^ (c' * (k' + 1)) := by
    have h1 : 2 * (k' + 1) ≤ 2 ^ (k' + 2) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le
    exact h1.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by nlinarith))
  have hzW : z.val < 2 ^ (c' * (k' + 1)) :=
    z.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (by nlinarith))
  obtain ⟨yS, hyS, h0, h1, h2, _, h4, h5, hmem, hr⟩ :=
    scSetup_exec (r := r) (hW_ge.trans' (le_max_right _ _)) hk'_2 hzW
  have hd0 : ∀ a : ℕ, 5 ≤ a → yS.mem a = 0 := fun a ha => by
    rw [hmem, show a = (a - 1) + 1 by omega, Data.init_mem_succ, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by
        simp
        omega)]
    rfl
  have hlog_le : Nat.clog 2 (k' + 1) ≤ k' + 1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr Nat.lt_two_pow_self.le
  have h6_le : 2 ^ (6 * (k' + 1)) ≤ 2 ^ (c' * (k' + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by omega))
  by_cases hlb : Nat.clog 2 (k' + 1) + z.val % 2 ^ Nat.clog 2 (k' + 1) ≤ k'
  · have hnot : ¬Cond.Holds (.lt (Fin.natAdd r 0) (Fin.natAdd r 5)) yS := by
      simpa [Cond.Holds, h0, h5] using hlb
    obtain ⟨yf, hyf, hyreg⟩ := scActive_exec hc hnw hW_ge he hlb h0 h1 h2 h4 h5 hd0 hr
    obtain ⟨n, hn, hex⟩ := hyS.seq (ExecWithin.branch_neg hnot hyf)
    have hpowc : 2 ^ (c * (k' + 1)) + 2 ^ (6 * (k' + 1)) ≤ 2 ^ (c' * (k' + 1)) := by
      have h1 : 2 ^ (c * (k' + 1)) ≤ 2 ^ (max c 6 * (k' + 1)) :=
        Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left _ _))
      have h2 : 2 ^ (6 * (k' + 1)) ≤ 2 ^ (max c 6 * (k' + 1)) :=
        Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_right _ _))
      have h3 : 2 ≤ 2 ^ (k' + 1) := Nat.one_lt_two_pow (by omega)
      have h2X : 2 * 2 ^ (max c 6 * (k' + 1)) ≤
          2 ^ (max c 6 * (k' + 1)) * 2 ^ (k' + 1) := by
        calc 2 * 2 ^ (max c 6 * (k' + 1))
            = 2 ^ (max c 6 * (k' + 1)) * 2 := by ring
          _ ≤ 2 ^ (max c 6 * (k' + 1)) * 2 ^ (k' + 1) := Nat.mul_le_mul_left _ h3
      rw [show c' * (k' + 1) = max c 6 * (k' + 1) + (k' + 1) by simp [c', add_mul], pow_add]
      omega
    have hpow6 := sc_time_pow6_le k'
    refine ⟨n + 1, by nlinarith, hyreg ▸ hex.executes (Fin.natAdd r 12)⟩
  · have hlt : Cond.Holds (.lt (Fin.natAdd r 0) (Fin.natAdd r 5)) yS := by
      simpa [Cond.Holds, h0, h5] using Nat.lt_of_not_ge hlb
    let yf := yS.set (Fin.natAdd r 12) 0
    have hbr : ExecWithin (c' * (k' + 1))
        (.branch (.lt (Fin.natAdd r 0) (Fin.natAdd r 5)) (.op (.const (Fin.natAdd r 12) 0))
          (scActiveCode p out)) yS yf 2 :=
      ExecWithin.branch_pos hlt (ExecWithin.const (fits_zero _))
    obtain ⟨n, hn, hex⟩ := hyS.seq hbr
    have hpack0 : packSmallConfig f k' z = 0 := by simp [packSmallConfig, hlb]
    have hy0 : yf.regs (Fin.natAdd r 12) = 0 := by simp [yf, Data.set]
    have hpow6 := (sc_time_pow6_le k').trans h6_le
    refine ⟨n + 1, by omega, hpack0 ▸ hy0 ▸ hex.executes (Fin.natAdd r 12)⟩

/-! ## Adaptive and non-adaptive lookup-table friendliness -/

/-- Adaptive `O_r(1)` reduction of `g` to one fixed finite family `ops : Fin q → BitOp` of
compatible operations, independent of the split parameter `r` (`1 ≤ a` existential multiplier
with word-width guard `max (a * L) w₀ ≤ w`). -/
@[expose] def LookupTableFriendly (g : BitOp) : Prop :=
  ∃ (a q : ℕ) (ops : Fin q → BitOp), 1 ≤ a ∧ (∀ i, LookupTableCompatible (ops i)) ∧
    ∀ r, 1 ≤ r →
      ∃ (s T w₀ nReg : ℕ) (srcL srcX dst : Fin nReg)
        (code : Code (extendBitOps .standard ops none) nReg),
        srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
        ∀ L w (x : Fin (2 ^ L)) (d : Data nReg),
          max (a * L) w₀ ≤ w → d.Bounded w → d.regs srcL = L → d.regs srcX = x.val →
          ∃ y, ExecWithin w (capBitOps (L / r + s) code) d y T ∧ y.regs dst = g L x

/-- 1-round parallel subclass of `LookupTableFriendly` (`qAns` injective and disjoint from
`srcL`, `srcX`, `qK`, and `qX`). -/
@[expose] def NonAdaptiveFriendly (g : BitOp) : Prop :=
  ∃ (a q : ℕ) (ops : Fin q → BitOp), 1 ≤ a ∧ (∀ i, LookupTableCompatible (ops i)) ∧
    ∀ r, 1 ≤ r →
      ∃ (m s T₁ T₂ w₀ nReg : ℕ) (which : Fin m → Fin q)
        (srcL srcX dst : Fin nReg) (qK qX qAns : Fin m → Fin nReg)
        (splitCode combineCode : Code .standard nReg),
        srcL ≠ srcX ∧ Function.Injective qAns ∧
        (∀ j, qAns j ≠ srcL ∧ qAns j ≠ srcX) ∧
        (∀ j₁ j₂, qAns j₁ ≠ qK j₂ ∧ qAns j₁ ≠ qX j₂) ∧
        IsRegOnlyCode splitCode ∧ ¬splitCode.ReadsWidth ∧
        IsRegOnlyCode combineCode ∧ ¬combineCode.ReadsWidth ∧
        ∀ L w (x : Fin (2 ^ L)) (d : Data nReg),
          max (a * L) w₀ ≤ w → d.Bounded w → d.regs srcL = L → d.regs srcX = x.val →
          ∃ y₁, ExecWithin w splitCode d y₁ T₁ ∧
            y₁.regs srcL = L ∧ y₁.regs srcX = x.val ∧
            (∀ j, ∃ _ : y₁.regs (qK j) ≤ L / r + s,
              ∃ hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j),
                Fits w (ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩)) ∧
            ∀ d₂ : Data nReg, d₂.mem = y₁.mem →
              (∀ i, (∀ j, qAns j ≠ i) → d₂.regs i = y₁.regs i) →
              (∀ j (hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j)),
                d₂.regs (qAns j) = ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩) →
              ∃ y₂, ExecWithin w combineCode d₂ y₂ T₂ ∧ y₂.regs dst = g L x

private def querySeq {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) (kMax : ℕ) :
    (t : ℕ) → t ≤ m → Code (extendBitOps .standard ops (some kMax)) nReg
  | 0, _ => .skip
  | t + 1, ht =>
    let j : Fin m := ⟨t, ht⟩
    .seq (querySeq ops which qK qX qAns kMax t (Nat.le_of_lt ht))
      (.op (.alu (.inr (which j)) (qAns j) ![qK j, qX j]))

private def querySeqUncapped {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) :
    (t : ℕ) → t ≤ m → Code (extendBitOps .standard ops none) nReg
  | 0, _ => .skip
  | t + 1, ht =>
    let j : Fin m := ⟨t, ht⟩
    .seq (querySeqUncapped ops which qK qX qAns t (Nat.le_of_lt ht))
      (.op (.alu (.inr (which j)) (qAns j) ![qK j, qX j]))

private theorem cap_querySeq {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) (kMax : ℕ) :
    ∀ t (ht : t ≤ m),
      capBitOps kMax (querySeqUncapped ops which qK qX qAns t ht) =
        querySeq ops which qK qX qAns kMax t ht
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [querySeqUncapped, querySeq, capBitOps, Cslib.Program.Code.map, Sum.map]
    rw [← cap_querySeq ops which qK qX qAns kMax t (Nat.le_of_lt ht)]
    rfl

private theorem querySeq_reg_nw {q m nReg : ℕ} (ops : Fin q → BitOp) (which : Fin m → Fin q)
    (qK qX qAns : Fin m → Fin nReg) :
    ∀ t (ht : t ≤ m),
      IsRegOnlyCode (querySeqUncapped ops which qK qX qAns t ht) ∧
      ¬(querySeqUncapped ops which qK qX qAns t ht).ReadsWidth
  | 0, _ => ⟨trivial, id⟩
  | t + 1, ht => by
    obtain ⟨h1, h2⟩ := querySeq_reg_nw ops which qK qX qAns t (Nat.le_of_lt ht)
    refine ⟨⟨h1, trivial⟩, fun h => h.elim h2 id⟩

private theorem querySeq_exec {q m nReg L s r w : ℕ} (ops : Fin q → BitOp)
    (which : Fin m → Fin q) (qK qX qAns : Fin m → Fin nReg)
    (hinj : Function.Injective qAns)
    (hdisj : ∀ j₁ j₂, qAns j₁ ≠ qK j₂ ∧ qAns j₁ ≠ qX j₂)
    {y₁ : Data nReg}
    (hq : ∀ j, ∃ _ : y₁.regs (qK j) ≤ L / r + s,
      ∃ hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j),
        Fits w (ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩)) :
    ∀ t (ht : t ≤ m), ∃ d₂ : Data nReg,
      ExecWithin w (querySeq ops which qK qX qAns (L / r + s) t ht) y₁ d₂ t ∧
      d₂.mem = y₁.mem ∧
      (∀ i, (∀ j : Fin m, j.val < t → qAns j ≠ i) → d₂.regs i = y₁.regs i) ∧
      (∀ (j : Fin m) (_ : j.val < t) (hx : y₁.regs (qX j) < 2 ^ y₁.regs (qK j)),
        d₂.regs (qAns j) = ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hx⟩)
  | 0, _ => ⟨y₁, ⟨0, Nat.zero_le _, .skip⟩, rfl, fun _ _ => rfl,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    obtain ⟨dprev, hprev, hmem, hrest, hvals⟩ :=
      querySeq_exec ops which qK qX qAns hinj hdisj hq t (Nat.le_of_lt ht)
    let j : Fin m := ⟨t, ht⟩
    obtain ⟨hcap, hxlt, hfit⟩ := hq j
    have hk_eq : dprev.regs (qK j) = y₁.regs (qK j) :=
      hrest (qK j) fun j' _ => (hdisj j' j).1
    have hx_eq : dprev.regs (qX j) = y₁.regs (qX j) :=
      hrest (qX j) fun j' _ => (hdisj j' j).2
    let v := ops (which j) (y₁.regs (qK j)) ⟨y₁.regs (qX j), hxlt⟩
    let dnext := dprev.set (qAns j) v
    have hfn : dprev.regs ∘ ![qK j, qX j] = ![y₁.regs (qK j), y₁.regs (qX j)] := by
      funext t
      fin_cases t
      · exact hk_eq
      · exact hx_eq
    have hinterp : (extendBitOps .standard ops (some (L / r + s))).interp w (.inr (which j))
        (dprev.regs ∘ ![qK j, qX j]) = some v := by
      dsimp only [extendBitOps]
      have hcond : ((some (L / r + s)).all fun x =>
          decide ((dprev.regs ∘ ![qK j, qX j]) 0 ≤ x)) = true ∧
          (dprev.regs ∘ ![qK j, qX j]) 1 < 2 ^ (dprev.regs ∘ ![qK j, qX j]) 0 := by
        simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, hk_eq, hx_eq]
        exact ⟨decide_eq_true hcap, hxlt⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one, hx_eq, v]
      have h_eq : ∀ {a b : ℕ} (ha : y₁.regs (qX j) < 2 ^ a) (hb : y₁.regs (qX j) < 2 ^ b),
          a = b → ops (which j) a ⟨y₁.regs (qX j), ha⟩ = ops (which j) b ⟨y₁.regs (qX j), hb⟩ := by
        rintro a b ha hb rfl
        rfl
      exact congrArg some (h_eq _ hxlt hk_eq)
    refine ⟨dnext, hprev.seq (ExecWithin.alu hinterp hfit), hmem,
      fun i hi => ?_, fun j' hj' hx' => ?_⟩
    · have hne : qAns j ≠ i := hi j (Nat.lt_succ_self t)
      simp only [dnext, Data.set, Function.update_of_ne hne.symm]
      exact hrest i fun j₀ hj₀ => hi j₀ (Nat.lt_succ_of_lt hj₀)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj') with heq | hlt
      · have hj_eq : j' = j := Fin.ext heq
        subst hj_eq
        simp [dnext, Data.set, v]
      · have hne : qAns j' ≠ qAns j := fun h => by
          have hjj' : j' = j := hinj h
          subst hjj'
          exact lt_irrefl _ hlt
        simp only [dnext, Data.set, Function.update_of_ne hne]
        exact hvals j' hlt hx'

private theorem cap_mapOp_eq {q nReg : ℕ} (ops : Fin q → BitOp) (kMax : ℕ)
    (c : Code .standard nReg) :
    capBitOps kMax (c.mapOp (baseHomExtendBitOps .standard ops none)) =
      c.mapOp (baseHomExtendBitOps .standard ops (some kMax)) := by
  dsimp only [capBitOps, Code.mapOp]
  refine code_map_comp_eq (fun o => ?_) c
  rcases o with o | _
  · cases o <;> rfl
  · rfl

private theorem isRegOnly_mapOp {B₁ B₂ : Basis} {r : ℕ} (h : B₁.Hom B₂) :
    ∀ c : Code B₁ r, IsRegOnlyCode c → IsRegOnlyCode (c.mapOp h)
  | .op o, ho => by cases o <;> exact ho
  | .skip, hc | .rand _ _, hc => hc
  | .seq c₁ c₂, ⟨h1, h2⟩ => ⟨isRegOnly_mapOp h c₁ h1, isRegOnly_mapOp h c₂ h2⟩
  | .branch _ c₁ c₂, ⟨h1, h2⟩ => ⟨isRegOnly_mapOp h c₁ h1, isRegOnly_mapOp h c₂ h2⟩
  | .loop _ c, hc | .loopUntil _ c, hc => isRegOnly_mapOp h c hc

/-- Every 1-round parallel `NonAdaptiveFriendly` function is `LookupTableFriendly`. -/
theorem NonAdaptiveFriendly.toLookupTableFriendly {g : BitOp} :
    NonAdaptiveFriendly g → LookupTableFriendly g := by
  rintro ⟨a, q, ops, ha, hops, hr⟩
  refine ⟨a, q, ops, ha, hops, fun r hr1 => ?_⟩
  obtain ⟨m, s, T₁, T₂, w₀, nReg, which, srcL, srcX, dst, qK, qX, qAns, splitCode, combineCode,
    hsrc, hinj, hdisjSrc, hdisjQ, hsReg, hsNW, hcReg, hcNW, hrun⟩ := hr r hr1
  let h0 := baseHomExtendBitOps .standard ops none
  let code := Code.seq (splitCode.mapOp h0)
    (Code.seq (querySeqUncapped ops which qK qX qAns m le_rfl) (combineCode.mapOp h0))
  have hreg : IsRegOnlyCode code :=
    ⟨isRegOnly_mapOp h0 splitCode hsReg, (querySeq_reg_nw ops which qK qX qAns m le_rfl).1,
      isRegOnly_mapOp h0 combineCode hcReg⟩
  have hnw : ¬code.ReadsWidth := by
    intro h
    rcases h with h | h | h
    · exact hsNW (Code.readsWidth_of_mapOp h0 h)
    · exact (querySeq_reg_nw ops which qK qX qAns m le_rfl).2 h
    · exact hcNW (Code.readsWidth_of_mapOp h0 h)
  refine ⟨s, T₁ + m + T₂, w₀, nReg, srcL, srcX, dst, code, hsrc, hreg, hnw, ?_⟩
  intro L w x d hw hb hL hX
  obtain ⟨y₁, hy₁, _, _, hq, hcomb⟩ := hrun L w x d hw hb hL hX
  obtain ⟨d₂, hd₂, hmem, hkeep, hvals⟩ :=
    querySeq_exec ops which qK qX qAns hinj hdisjQ hq m le_rfl
  obtain ⟨y₂, hy₂, hdst⟩ := hcomb d₂ hmem (fun i hi => hkeep i fun j _ => hi j)
    (fun j hx => hvals j j.isLt hx)
  refine ⟨y₂, ?_, hdst⟩
  have heq : capBitOps (L / r + s) code =
      Code.seq (splitCode.mapOp (baseHomExtendBitOps .standard ops (some (L / r + s))))
        (Code.seq (querySeq ops which qK qX qAns (L / r + s) m le_rfl)
          (combineCode.mapOp (baseHomExtendBitOps .standard ops (some (L / r + s))))) := by
    simp only [code, capBitOps, Cslib.Program.Code.map]
    rw [← cap_mapOp_eq ops (L / r + s) splitCode, ← cap_mapOp_eq ops (L / r + s) combineCode,
      ← cap_querySeq ops which qK qX qAns (L / r + s) m le_rfl]
    rfl
  rw [heq]
  exact ((hy₁.mapOp _).seq (hd₂.seq (hy₂.mapOp _))).mono (by omega)

/-! ## Strictly `n`-free `.atCap` envelopes and `.atSize` / `.atWordWidth` corollaries -/

/-- Primary `n`-free envelope for `LookupTableCompatible` up to runtime bit cap `L`: table size
`≤ C * 2 ^ (2 * L)` bits and build work `≤ C * 2 ^ ((c + 1) * L)`. -/
theorem LookupTableCompatible.atCap {f : BitOp} (hf : LookupTableCompatible f) :
    ∃ c C : ℕ, CompatibleAt c f ∧
      ∀ L, 2 ^ (L + 1) * (c * (L + 1)) ≤ C * 2 ^ (2 * L) ∧
        2 ^ (L + 1) * 2 ^ (c * (L + 1)) ≤ C * 2 ^ ((c + 1) * L) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c, max (2 * c) (2 ^ (c + 1)), hc, fun L => ⟨?_, ?_⟩⟩
  · have h1 : c * (L + 1) ≤ c * 2 ^ L := Nat.mul_le_mul_left c Nat.lt_two_pow_self
    calc 2 ^ (L + 1) * (c * (L + 1))
        ≤ 2 ^ (L + 1) * (c * 2 ^ L) := Nat.mul_le_mul_left _ h1
      _ = (2 * c) * (2 ^ L * 2 ^ L) := by
        rw [pow_succ']
        ring
      _ ≤ max (2 * c) (2 ^ (c + 1)) * 2 ^ (2 * L) := by
          rw [← pow_add, ← two_mul]
          exact Nat.mul_le_mul_right _ (le_max_left _ _)
  · have heq : 2 ^ (L + 1) * 2 ^ (c * (L + 1)) = 2 ^ (c + 1) * 2 ^ ((c + 1) * L) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    rw [heq]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)

private theorem real_two_pow_le_two_rpow {m : ℕ} {x : ℝ} (hx : (m : ℝ) ≤ x) :
    ((2 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ x := by
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx

private theorem clamp_div_bounds (A B : ℕ) (hBA : B ≤ A + 1) {ε : ℝ} (hε : 0 < ε) :
    let r := max 1 ⌈((A + 1 : ℕ) : ℝ) / min ε (1 / 2)⌉₊
    1 ≤ r ∧ 2 * B ≤ r ∧ ∀ N : ℕ, ((A + 1 : ℕ) : ℝ) * (N / r : ℕ) ≤ ε * N := by
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  let r := max 1 ⌈((A + 1 : ℕ) : ℝ) / ε'⌉₊
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr_ge : ((A + 1 : ℕ) : ℝ) / ε' ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have h2B : 2 * B ≤ r := by
    have hεhalf : ε' ≤ 1 / 2 := min_le_right _ _
    have h1 : ((2 * B : ℕ) : ℝ) ≤ ((A + 1 : ℕ) : ℝ) / ε' := by
      rw [le_div_iff₀ hε']
      cast_nlinarith
    exact_mod_cast h1.trans hr_ge
  refine ⟨hr1, h2B, fun N => ?_⟩
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hdiv : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r :=
    (le_div_iff₀ hrpos).mpr (by exact_mod_cast Nat.div_mul_le_self N r)
  have hA : ((A + 1 : ℕ) : ℝ) / r ≤ ε' := (div_le_iff₀ hrpos).mpr <| by
    have := (div_le_iff₀ hε').mp hr_ge
    cast_linarith
  calc ((A + 1 : ℕ) : ℝ) * (N / r : ℕ)
      ≤ ((A + 1 : ℕ) : ℝ) * ((N : ℝ) / r) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (((A + 1 : ℕ) : ℝ) / r) * N := by ring
    _ ≤ ε' * N := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg N)
    _ ≤ ε * N := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)

private theorem mul_log_div_add_one_lt_logWidth {c m n : ℕ} (hm1 : 1 ≤ m)
    (hlog_ge : 2 * m * c ≤ Nat.log 2 n) (hm_2c : 2 * c ≤ m) :
    c * (Nat.log 2 n / m + 1) < logWidth 1 n := by
  have hdiv : 2 * (c * (Nat.log 2 n / m)) ≤ Nat.log 2 n :=
    (by ring : 2 * (c * (Nat.log 2 n / m)) = (2 * c) * (Nat.log 2 n / m)).trans_le
      ((Nat.mul_le_mul_right _ hm_2c).trans (Nat.mul_div_le _ _))
  have h2c : 2 * c ≤ Nat.log 2 n :=
    (Nat.le_mul_of_pos_right (2 * c) hm1).trans (by linear_combination hlog_ge)
  have hc_le : c * (Nat.log 2 n / m + 1) ≤ Nat.log 2 n := by
    have : 2 * (c * (Nat.log 2 n / m + 1)) = 2 * (c * (Nat.log 2 n / m)) + 2 * c := by ring
    omega
  simp only [logWidth, one_mul]
  omega

private theorem two_rpow_mul_log_le {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 ≤ δ) :
    (2 : ℝ) ^ (δ * Nat.log 2 M) ≤ (M : ℝ) ^ δ := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) hδ

/-- Primary `n`-free envelope for `LookupTableFriendly` up to runtime bit cap `L` (`2 ^ (ε * L)`
table size and build work). All runtime calls `k ≤ L` share one table at `kMax = L / r + s`. -/
theorem LookupTableFriendly.atCap {g : BitOp} (hg : LookupTableFriendly g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a q cMax r s T w₀ nReg C : ℕ) (ops : Fin q → BitOp)
      (srcL srcX dst : Fin nReg) (code : Code (extendBitOps .standard ops none) nReg),
      1 ≤ a ∧ 1 ≤ r ∧ srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
      (∀ i, CompatibleAt cMax (ops i)) ∧
      ∀ L w k (x : Fin (2 ^ k)) (d : Data nReg),
        k ≤ L → max (a * L) w₀ ≤ w → d.Bounded w → d.regs srcL = k → d.regs srcX = x.val →
        let kMax := L / r + s
        cMax * (kMax + 1) < w ∧
        ((q * 2 ^ (kMax + 1) * (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ (ε * L) ∧
        ((q * 2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ (ε * L) ∧
        ∃ y, ExecWithin w (capBitOps kMax code) d y T ∧ y.regs dst = g k x := by
  obtain ⟨a, q, ops, ha, hops, hstep⟩ := hg
  choose cᵢ hcᵢ using hops
  let cMax := max 2 ((Finset.univ : Finset (Fin q)).sup cᵢ)
  have hcMax : ∀ i, CompatibleAt cMax (ops i) := fun i =>
    (hcᵢ i).mono (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
  obtain ⟨hr1, hr_2c, hLr_all⟩ := clamp_div_bounds cMax cMax (by omega) hε
  let r := max 1 ⌈((cMax + 1 : ℕ) : ℝ) / min ε (1 / 2)⌉₊
  obtain ⟨s, T, w₀, nReg, srcL, srcX, dst, code, hsrc, hreg, hnw, hrun⟩ := hstep r hr1
  let C := q * 2 ^ ((cMax + 1) * (s + 1))
  refine ⟨a, q, cMax, r, s, T, max w₀ (2 * cMax * (s + 1) + 2), nReg, C, ops, srcL, srcX, dst,
    code, ha, hr1, hsrc, hreg, hnw, hcMax, fun L w k x d hkL hw hb hkL_reg hx_reg => ?_⟩
  have hLw : L ≤ w := (Nat.le_mul_of_pos_left L ha).trans ((le_max_left _ _).trans hw)
  have hw0 : 2 * cMax * (s + 1) + 2 ≤ w := (le_max_right _ _).trans ((le_max_right _ _).trans hw)
  have hdiv : 2 * (cMax * (L / r)) ≤ L :=
    (by ring : 2 * (cMax * (L / r)) = (2 * cMax) * (L / r)).trans_le
      ((Nat.mul_le_mul_right _ hr_2c).trans (Nat.mul_div_le L r))
  have hlt_w : cMax * (L / r + s + 1) < w := by
    have : 2 * (cMax * (L / r + s + 1)) = 2 * (cMax * (L / r)) + 2 * cMax * (s + 1) := by ring
    omega
  have hexp_real : (((L / r + s + 1) + cMax * (L / r + s + 1) : ℕ) : ℝ) ≤
      ((cMax + 1) * (s + 1) : ℕ) + ε * L := by
    have := hLr_all L
    calc (((L / r + s + 1) + cMax * (L / r + s + 1) : ℕ) : ℝ)
        = ((cMax + 1 : ℕ) : ℝ) * (L / r : ℕ) + ((cMax + 1) * (s + 1) : ℕ) := by
          push_cast
          ring
      _ ≤ ε * L + ((cMax + 1) * (s + 1) : ℕ) := add_le_add this le_rfl
      _ = ((cMax + 1) * (s + 1) : ℕ) + ε * L := add_comm _ _
  have hreal2 : ((q * 2 ^ (L / r + s + 1) * 2 ^ (cMax * (L / r + s + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * (2 : ℝ) ^ (ε * L) := by
    have h2 := real_two_pow_le_two_rpow hexp_real
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast] at h2
    calc ((q * 2 ^ (L / r + s + 1) * 2 ^ (cMax * (L / r + s + 1)) : ℕ) : ℝ)
        = (q : ℝ) * ((2 ^ ((L / r + s + 1) + cMax * (L / r + s + 1)) : ℕ) : ℝ) := by
          rw [mul_assoc, ← pow_add]
          push_cast
          rfl
      _ ≤ (q : ℝ) * (((2 ^ ((cMax + 1) * (s + 1)) : ℕ) : ℝ) * (2 : ℝ) ^ (ε * L)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Nat.cast_nonneg q)
      _ = (C : ℝ) * (2 : ℝ) ^ (ε * L) := by
          simp only [C]
          push_cast
          ring
  have hreal1 : ((q * 2 ^ (L / r + s + 1) * (cMax * (L / r + s + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * (2 : ℝ) ^ (ε * L) :=
    (by exact_mod_cast Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le :
      ((_ : ℕ) : ℝ) ≤ _).trans hreal2
  have hw_k : max (a * k) w₀ ≤ w :=
    (max_le_max (Nat.mul_le_mul_left a hkL) (le_max_left _ _)).trans hw
  obtain ⟨y, hy, hgy⟩ := hrun k w x d hw_k hb hkL_reg hx_reg
  have hcap_le : k / r + s ≤ L / r + s := Nat.add_le_add_right (Nat.div_le_div_right hkL) s
  have hy' := hy.mapSimulates (cappedSimulatesCapped .standard ops hcap_le)
  rw [capBitOps_mapSimulates_capped hcap_le code] at hy'
  exact ⟨hlt_w, hreal1, hreal2, y, hy', hgy⟩

/-- Thin `n`-indexed corollary of `LookupTableCompatible.atCap` (`δ` clamped internally, explicit
chunk size `k = Nat.log 2 n / m`). -/
theorem LookupTableCompatible.atSize {f : BitOp} (hf : LookupTableCompatible f)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c m C n₀ : ℕ, CompatibleAt c f ∧ 1 ≤ m ∧ 1 ≤ n₀ ∧
      ∀ n, n₀ ≤ n → let k := Nat.log 2 n / m
        c * (k + 1) < logWidth 1 n ∧
        ((2 ^ (k + 1) * (c * (k + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ δ ∧
        ((2 ^ (k + 1) * 2 ^ (c * (k + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ δ := by
  obtain ⟨c, C, hc, hcap⟩ := hf.atCap
  obtain ⟨hm1, hm_2c, hNm_all⟩ := clamp_div_bounds c c (by omega) hδ
  let m := max 1 ⌈((c + 1 : ℕ) : ℝ) / min δ (1 / 2)⌉₊
  let n₀ := 2 ^ (2 * m * c)
  refine ⟨c, m, C, n₀, hc, hm1, Nat.two_pow_pos _, fun n hn => ?_⟩
  have hn_pos : 1 ≤ n := (Nat.two_pow_pos _).trans_le hn
  have hlog_ge : 2 * m * c ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by simpa [n₀] using hn)
  have hlogw : c * (Nat.log 2 n / m + 1) < logWidth 1 n :=
    mul_log_div_add_one_lt_logWidth hm1 hlog_ge hm_2c
  have hpow_le : (((c + 1) * (Nat.log 2 n / m) : ℕ) : ℝ) ≤ δ * Nat.log 2 n := by
    simpa [m, Nat.cast_mul] using hNm_all (Nat.log 2 n)
  have h2_n := (real_two_pow_le_two_rpow hpow_le).trans (two_rpow_mul_log_le hn_pos hδ.le)
  have hcapk := hcap (Nat.log 2 n / m)
  have hr2 : ((2 ^ (Nat.log 2 n / m + 1) * 2 ^ (c * (Nat.log 2 n / m + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * (n : ℝ) ^ δ :=
    (by exact_mod_cast hcapk.2 : ((_ : ℕ) : ℝ) ≤ _).trans
      (mul_le_mul_of_nonneg_left h2_n (Nat.cast_nonneg C))
  have hpow2 : 2 ^ (2 * (Nat.log 2 n / m)) ≤ 2 ^ ((c + 1) * (Nat.log 2 n / m)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hc.1))
  have hr1 : ((2 ^ (Nat.log 2 n / m + 1) * (c * (Nat.log 2 n / m + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * (n : ℝ) ^ δ :=
    (by exact_mod_cast hcapk.1 : ((_ : ℕ) : ℝ) ≤ _).trans
      (mul_le_mul_of_nonneg_left ((by exact_mod_cast hpow2 : ((_ : ℕ) : ℝ) ≤ _).trans h2_n)
        (Nat.cast_nonneg C))
  exact ⟨hlogw, hr1, hr2⟩

/-- Existential natural-number size corollary of `LookupTableCompatible.atCap`, yielding `O(n)`
table size and build work for `m = max (2 * c) (c + 1)`. -/
theorem LookupTableCompatible.atSize_nat {f : BitOp} (hf : LookupTableCompatible f) :
    ∃ c m C n₀ : ℕ, CompatibleAt c f ∧ 1 ≤ m ∧ 1 ≤ n₀ ∧
      ∀ n, n₀ ≤ n → let k := Nat.log 2 n / m
        c * (k + 1) < logWidth 1 n ∧
        2 ^ (k + 1) * (c * (k + 1)) ≤ C * n ∧
        2 ^ (k + 1) * 2 ^ (c * (k + 1)) ≤ C * n := by
  obtain ⟨c, C, hc, hcap⟩ := hf.atCap
  let m := max (2 * c) (c + 1)
  refine ⟨c, m, C, 2 ^ (2 * m * c), hc, by omega, Nat.two_pow_pos _, fun n hn => ?_⟩
  have hn_pos : 1 ≤ n := (Nat.two_pow_pos _).trans_le hn
  have hlogw : c * (Nat.log 2 n / m + 1) < logWidth 1 n :=
    mul_log_div_add_one_lt_logWidth (by omega) (Nat.le_log_of_pow_le Nat.one_lt_two hn)
      (le_max_left _ _)
  have hpow_n : 2 ^ ((c + 1) * (Nat.log 2 n / m)) ≤ n :=
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans
      (Nat.mul_div_le _ _))).trans (Nat.pow_log_le_self 2 (by omega))
  have hpow2_n : 2 ^ (2 * (Nat.log 2 n / m)) ≤ n :=
    (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hc.1))).trans hpow_n
  obtain ⟨h1, h2⟩ := hcap (Nat.log 2 n / m)
  exact ⟨hlogw, h1.trans (Nat.mul_le_mul_left C hpow2_n), h2.trans (Nat.mul_le_mul_left C hpow_n)⟩

/-- Thin `n`-indexed corollary of `LookupTableFriendly.atCap` at `L = M * Nat.log 2 n` and
`ε = δ / M`. -/
theorem LookupTableFriendly.atSize {g : BitOp} (hg : LookupTableFriendly g)
    (M : ℕ) (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a q cMax r s T w₀ nReg C : ℕ) (ops : Fin q → BitOp)
      (srcL srcX dst : Fin nReg) (code : Code (extendBitOps .standard ops none) nReg),
      1 ≤ a ∧ 1 ≤ r ∧ srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
      (∀ i, CompatibleAt cMax (ops i)) ∧
      ∀ n w k (x : Fin (2 ^ k)) (d : Data nReg),
        1 ≤ n → k ≤ M * Nat.log 2 n → max (a * (M * Nat.log 2 n)) w₀ ≤ w →
        d.Bounded w → d.regs srcL = k → d.regs srcX = x.val →
        let kMax := (M * Nat.log 2 n) / r + s
        cMax * (kMax + 1) < w ∧
        ((q * 2 ^ (kMax + 1) * (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ δ ∧
        ((q * 2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ δ ∧
        ∃ y, ExecWithin w (capBitOps kMax code) d y T ∧ y.regs dst = g k x := by
  have hε : 0 < δ / M := div_pos hδ (by exact_mod_cast hM)
  obtain ⟨a, q, cMax, r, s, T, w₀, nReg, C, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, hcap⟩ := hg.atCap hε
  refine ⟨a, q, cMax, r, s, T, w₀, nReg, C, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, fun n w k x d hn hk hw hb hL hX => ?_⟩
  obtain ⟨hwlt, h1, h2, y, hy, hgy⟩ := hcap (M * Nat.log 2 n) w k x d hk hw hb hL hX
  have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have heq : (δ / M) * ((M * Nat.log 2 n : ℕ) : ℝ) = δ * Nat.log 2 n := by
    push_cast
    field_simp [hMpos]
  have hrpow := heq ▸ two_rpow_mul_log_le hn hδ.le
  exact ⟨hwlt, h1.trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg C)),
    h2.trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg C)), y, hy, hgy⟩

/-- Thin word-width corollary of `LookupTableFriendly.atCap` for `L ≤ logWidth C_w M` and
`ε = δ / C_w`, giving `O_δ(M ^ δ)` table space and build work with an existential multiplier
`1 ≤ a` (`max (a * L) w₀ ≤ w`). -/
theorem LookupTableFriendly.atWordWidth {g : BitOp} (hg : LookupTableFriendly g)
    (C_w : ℕ) (hCw : 1 ≤ C_w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a q cMax r s T w₀ nReg C : ℕ) (ops : Fin q → BitOp)
      (srcL srcX dst : Fin nReg) (code : Code (extendBitOps .standard ops none) nReg),
      1 ≤ a ∧ 1 ≤ r ∧ srcL ≠ srcX ∧ IsRegOnlyCode code ∧ ¬code.ReadsWidth ∧
      (∀ i, CompatibleAt cMax (ops i)) ∧
      ∀ M L w k (x : Fin (2 ^ k)) (d : Data nReg),
        1 ≤ M → L ≤ logWidth C_w M → k ≤ L → max (a * L) w₀ ≤ w →
        d.Bounded w → d.regs srcL = k → d.regs srcX = x.val →
        let kMax := L / r + s
        cMax * (kMax + 1) < w ∧
        ((q * 2 ^ (kMax + 1) * (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (M : ℝ) ^ δ ∧
        ((q * 2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1)) : ℕ) : ℝ) ≤ (C : ℝ) * (M : ℝ) ^ δ ∧
        ∃ y, ExecWithin w (capBitOps kMax code) d y T ∧ y.regs dst = g k x := by
  obtain ⟨a, q, cMax, r, s, T, w₀, nReg, C₀, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, hcap⟩ :=
      hg.atCap (div_pos hδ (Nat.cast_pos.mpr (by omega : 0 < C_w)))
  let C := C₀ * ⌈(2 : ℝ) ^ δ⌉₊
  refine ⟨a, q, cMax, r, s, T, w₀, nReg, C, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, fun M L w k x d hM hL hk hw hb hLreg hXreg => ?_⟩
  obtain ⟨hwlt, h1, h2, y, hy, hgy⟩ := hcap L w k x d hk hw hb hLreg hXreg
  have hCw_pos : (C_w : ℝ) ≠ 0 := by exact_mod_cast (by omega : C_w ≠ 0)
  have h1' : (δ / C_w) * L ≤ δ * (Nat.log 2 M + 1) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hL : (L : ℝ) ≤ C_w * (Nat.log 2 M + 1))
      (by positivity)).trans_eq (by field_simp [hCw_pos])
  have h2' : (2 : ℝ) ^ (δ * (Nat.log 2 M + 1)) = (2 : ℝ) ^ δ * (2 : ℝ) ^ (δ * Nat.log 2 M) := by
    rw [mul_add, mul_one, Real.rpow_add (by norm_num), mul_comm]
  have hL_le : (2 : ℝ) ^ ((δ / C_w) * L) ≤ (2 : ℝ) ^ δ * (M : ℝ) ^ δ :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1').trans <|
      h2'.trans_le (mul_le_mul_of_nonneg_left (two_rpow_mul_log_le hM hδ.le) (by positivity))
  have hC_bound : (C₀ : ℝ) * (2 : ℝ) ^ ((δ / C_w) * L) ≤ (C : ℝ) * (M : ℝ) ^ δ :=
    (mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg C₀)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
        (Nat.cast_nonneg C₀)).trans_eq (by
          simp only [C]
          push_cast
          ring)
  exact ⟨hwlt, h1.trans hC_bound, h2.trans hC_bound, y, hy, hgy⟩

end Cslib.WordRAM.FourRussians

end
