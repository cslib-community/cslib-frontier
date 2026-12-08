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
* `Cslib.WordRAM.FourRussians.CompatibleAt`, `Cslib.WordRAM.FourRussians.LookupTableCompatible`:
  `n`-free single-exponent compatibility predicate.
* `Cslib.WordRAM.FourRussians.LookupTableFriendly`,
  `Cslib.WordRAM.FourRussians.NonAdaptiveFriendly`: adaptive and 1-round parallel fixed-family
  sub-table reducibility predicates.

## Main results

* `Cslib.WordRAM.FourRussians.prefixIndex_pos`, `Cslib.WordRAM.FourRussians.prefixIndex_lt`,
  `Cslib.WordRAM.FourRussians.prefixIndex_injective`: bounds and injectivity of `prefixIndex`.
* `Cslib.WordRAM.FourRussians.lookupTableCompatible_iff_bounds`,
  `Cslib.WordRAM.FourRussians.LookupTableCompatible.of_exact`,
  `Cslib.WordRAM.FourRussians.LookupTableCompatible.of_polyTime`: equivalence and constructors for
  `LookupTableCompatible`.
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
      ∃ (a c d r : ℕ) (p : Program .standard r), ¬p.ReadsWidth ∧
        ∀ k (x : Fin (2 ^ k)), f k x < 2 ^ (a * (k + 1)) ∧
          ∃ t ≤ 2 ^ (c * (k + 1)),
            Executes (d * (k + 1)) p (.init [k, x.val]) (f k x) t := by
  constructor
  · rintro ⟨c, hc, r, p, hnw, hrun⟩
    exact ⟨c, c, c, r, p, hnw, fun k x =>
      ⟨CompatibleAt.output_lt ⟨hc, r, p, hnw, hrun⟩ k x, hrun k x⟩⟩
  · rintro ⟨_, c₀, d, r, p, hnw, hrun⟩
    refine ⟨max 2 (max c₀ d), le_max_left _ _, r, p, hnw, fun k x => ?_⟩
    obtain ⟨_, t, ht, hex⟩ := hrun k x
    exact ⟨t, ht.trans (Nat.pow_le_pow_right two_pos
        (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_left _ _)))),
      hex.mono_width hnw
        (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right _ _)))⟩

/-- Build `LookupTableCompatible` from a structured `Code .exact` program running in at most
`2 ^ (c * (k + 1)) - 1` steps. -/
theorem LookupTableCompatible.of_exact {f : BitOp} {c r : ℕ} (p : Code .exact r)
    (out : Fin r) (hnw : ¬p.ReadsWidth)
    (he : ∀ k (x : Fin (2 ^ k)),
      ∃ y, ExecWithin (c * (k + 1)) p (.init [k, x.val]) y (2 ^ (c * (k + 1)) - 1) ∧
        y.regs out = f k x) : LookupTableCompatible f := by
  let p' : Code .standard r := p.mapSimulates .exactStandard
  have hnw' : ¬p'.ReadsWidth := fun h => hnw (Code.readsWidth_of_mapSimulates .exactStandard h)
  have hnwP : ¬(p'.program out).ReadsWidth := Code.not_readsWidth_program hnw' out
  refine ⟨max c 2, le_max_right _ _, r, p'.program out, hnwP, fun k x => ?_⟩
  obtain ⟨y, ⟨n, hn, hex⟩, hreg⟩ := he k x
  have hex' := ((hex.mapSimulates .exactStandard).executes out).mono_width hnwP
    (Nat.mul_le_mul_right _ (le_max_left c 2))
  refine ⟨n + 1, ?_, hreg ▸ hex'⟩
  have hpow : 2 ^ (c * (k + 1)) ≤ 2 ^ (max c 2 * (k + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hpos : 0 < 2 ^ (c * (k + 1)) := Nat.two_pow_pos _
  omega

/-- Build `LookupTableCompatible` from any polynomially time-bounded width-blind standard
program. -/
theorem LookupTableCompatible.of_polyTime {f : BitOp} {T : ℕ → ℕ}
    (hT : PolynomiallyBounded T) {d r : ℕ} (p : Program .standard r)
    (hnw : ¬p.ReadsWidth)
    (he : ∀ k (x : Fin (2 ^ k)),
      ∃ t ≤ T k, Executes (d * (k + 1)) p (.init [k, x.val]) (f k x) t) :
    LookupTableCompatible f := by
  obtain ⟨c₀, deg, hpoly⟩ := polynomiallyBounded_iff_le.mp hT
  let c := max 2 (max d (c₀ + deg))
  refine ⟨c, le_max_left _ _, r, p, hnw, fun k x => ?_⟩
  obtain ⟨t, ht, hex⟩ := he k x
  have hc0 : c₀ ≤ 2 ^ c₀ := Nat.lt_two_pow_self.le
  have hk1 : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
  have hpow : T k ≤ 2 ^ (c * (k + 1)) := calc
    T k ≤ c₀ * (k + 1) ^ deg := hpoly k
    _ ≤ 2 ^ c₀ * (2 ^ (k + 1)) ^ deg := Nat.mul_le_mul hc0 (Nat.pow_le_pow_left hk1 deg)
    _ = 2 ^ (c₀ + deg * (k + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_comm]
    _ ≤ 2 ^ (c * (k + 1)) := Nat.pow_le_pow_right two_pos (by
      have h1 : c₀ ≤ c₀ * (k + 1) := Nat.le_mul_of_pos_right c₀ (Nat.succ_pos k)
      have h2 : c₀ + deg ≤ c := le_max_of_le_right (le_max_right _ _)
      nlinarith)
  exact ⟨t, ht.trans hpow,
    hex.mono_width hnw (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_left _ _)))⟩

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
`ε = δ / max M 1`. -/
theorem LookupTableFriendly.atSize {g : BitOp} (hg : LookupTableFriendly g)
    (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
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
  let M' := max M 1
  have hM'_pos : 0 < (M' : ℝ) := by exact_mod_cast (by omega : 0 < M')
  have hε : 0 < δ / M' := div_pos hδ hM'_pos
  obtain ⟨a, q, cMax, r, s, T, w₀, nReg, C, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, hcap⟩ := hg.atCap hε
  refine ⟨a, q, cMax, r, s, T, w₀, nReg, C, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, fun n w k x d hn hk hw hb hL hX => ?_⟩
  obtain ⟨hwlt, h1, h2, y, hy, hgy⟩ := hcap (M * Nat.log 2 n) w k x d hk hw hb hL hX
  have hM_le_real : ((M * Nat.log 2 n : ℕ) : ℝ) ≤ (M' : ℝ) * Nat.log 2 n := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left M 1) (Nat.cast_nonneg _)
  have hexp_le : (δ / M') * ((M * Nat.log 2 n : ℕ) : ℝ) ≤ δ * Nat.log 2 n :=
    (mul_le_mul_of_nonneg_left hM_le_real (by positivity)).trans_eq (by
      field_simp [hM'_pos.ne'])
  have hrpow : (2 : ℝ) ^ ((δ / M') * ((M * Nat.log 2 n : ℕ) : ℝ)) ≤ (n : ℝ) ^ δ :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans (two_rpow_mul_log_le hn hδ.le)
  exact ⟨hwlt, h1.trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg C)),
    h2.trans (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg C)), y, hy, hgy⟩

/-- Thin word-width corollary of `LookupTableFriendly.atCap` for `L ≤ logWidth C_w M` and
`ε = δ / max C_w 1`, giving `O_δ(M ^ δ)` table space and build work with an existential multiplier
`1 ≤ a` (`max (a * L) w₀ ≤ w`). -/
theorem LookupTableFriendly.atWordWidth {g : BitOp} (hg : LookupTableFriendly g)
    (C_w : ℕ) {δ : ℝ} (hδ : 0 < δ) :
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
  let C_w' := max C_w 1
  have hCw'_pos : 0 < (C_w' : ℝ) := by exact_mod_cast (by omega : 0 < C_w')
  obtain ⟨a, q, cMax, r, s, T, w₀, nReg, C₀, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, hcap⟩ := hg.atCap (div_pos hδ hCw'_pos)
  let C := C₀ * ⌈(2 : ℝ) ^ δ⌉₊
  refine ⟨a, q, cMax, r, s, T, w₀, nReg, C, ops, srcL, srcX, dst, code,
    ha, hr1, hsrc, hreg, hnw, hcMax, fun M L w k x d hM hL hk hw hb hLreg hXreg => ?_⟩
  obtain ⟨hwlt, h1, h2, y, hy, hgy⟩ := hcap L w k x d hk hw hb hLreg hXreg
  have hL_le : L ≤ C_w' * (Nat.log 2 M + 1) :=
    Nat.le_trans hL (Nat.mul_le_mul_right _ (le_max_left C_w 1))
  have h1' : (δ / C_w') * L ≤ δ * (Nat.log 2 M + 1) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hL_le : (L : ℝ) ≤ C_w' * (Nat.log 2 M + 1))
      (by positivity)).trans_eq (by field_simp [hCw'_pos.ne'])
  have h2' : (2 : ℝ) ^ (δ * (Nat.log 2 M + 1)) = (2 : ℝ) ^ δ * (2 : ℝ) ^ (δ * Nat.log 2 M) := by
    rw [mul_add, mul_one, Real.rpow_add (by norm_num), mul_comm]
  have hL_le_rpow : (2 : ℝ) ^ ((δ / C_w') * L) ≤ (2 : ℝ) ^ δ * (M : ℝ) ^ δ :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) h1').trans <|
      h2'.trans_le (mul_le_mul_of_nonneg_left (two_rpow_mul_log_le hM hδ.le) (by positivity))
  have hC_bound : (C₀ : ℝ) * (2 : ℝ) ^ ((δ / C_w') * L) ≤ (C : ℝ) * (M : ℝ) ^ δ :=
    (mul_le_mul_of_nonneg_left hL_le_rpow (Nat.cast_nonneg C₀)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
        (Nat.cast_nonneg C₀)).trans_eq (by
          simp only [C]
          push_cast
          ring)
  exact ⟨hwlt, h1.trans hC_bound, h2.trans hC_bound, y, hy, hgy⟩

end Cslib.WordRAM.FourRussians

end
