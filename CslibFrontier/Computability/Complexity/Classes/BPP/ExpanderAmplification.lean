/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Expander.Chernoff
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Randomness-efficient error amplification for `BPP`, `PromiseBPP`, and `RP`

Naive independent-trial error reduction
(`CslibFrontier.Computability.Complexity.Classes.BPP.Amplification` and
`CslibFrontier.Computability.Complexity.Classes.RP`) amplifies error to `2 ^ (-q(n))` using
`12 * q(n) * p(n)` or `q(n) * p(n)` random bits, incurring a multiplicative blowup in the base
randomness `p(n)`. Following Ajtai, Komlós, and Szemerédi [AjtaiKomlosSzemeredi1987] for one-sided
expander-walk hitting (`RP`/`PromiseRP`) and Cohen and Wigderson [CohenWigderson1989], Impagliazzo
and Zuckerman [ImpagliazzoZuckerman1989], and Gillman [Gillman1998] for two-sided expander-walk
Chernoff amplification (`BPP`/`PromiseBPP`) (see also [AroraBarak09] and
[HooryLinialWigderson2006]), this module replaces independent blocks with a random walk on the
explicit `16`-regular lazy shear-translation expander
`(Cslib.RotationMap.shearTranslation (2 ^ h)).lazy` on `ZMod (2 ^ h) × ZMod (2 ^ h)`, reducing the
randomness requirement to an **additive** `p(n) + O(q(n))` bits.

## Zero-bias binary walk layout

Given `m = p(n)` base coin bits, let `h = (m + 1) / 2` so `m ≤ 2 * h ≤ m + 1`.
* Each vertex `(x, y) ∈ ZMod (2 ^ h) × ZMod (2 ^ h)` encodes as `2 * h` bits via little-endian
  `h`-bit words (`Cslib.BitString.lowBits h x.val ++ Cslib.BitString.lowBits h y.val`), and taking
  the `m`-bit prefix maps vertices onto `BitString m` either `1`-to-`1` (`m` even) or `2`-to-`1`
  (`m` odd), preserving acceptance density identically with zero modulo bias.
* Each of the `16 = 2 ^ 4` neighbors of `(shearTranslation (2 ^ h)).lazy` is indexed bijectively by
  `4` random bits (`Cslib.RotationMap.lazyShearEdgeEquiv`), and each step on
  `ZMod (2 ^ h) × ZMod (2 ^ h)` is computed via division-free modular addition, subtraction,
  increment, and decrement (`Cslib.Complexity.shearStepNat`), certified in polynomial time on
  native `MultiTapeTM`.
* A `t`-step walk consumes `2 * h + 4 * t ≤ p(n) + 1 + 4 * t` random bits and evaluates the base
  verifier on all `t + 1` visited vertices in one bounded-state fold
  (`Cslib.Complexity.expanderWalkAcceptCount`).

## Main definitions

* `Cslib.Complexity.expanderRpStepFactor`, `Cslib.Complexity.expanderBppStepFactor`: explicit walk
  step factors derived from `spectralExpansion_lazy_shearTranslation_le` (`λ ≤ 1 - 1 / 8192`).
* `Cslib.Complexity.shearStepNat`: division-free bit-level transition on `ZMod M × ZMod M`.
* `Cslib.Complexity.expanderWalkAcceptCount`: number of accepting vertices along the `t`-step walk.
* `Cslib.Complexity.expanderWalkAny`: one-sided disjunction along the expander walk.
* `Cslib.Complexity.expanderWalkMajority`: strict majority vote along the expander walk.

## Main results

* `Cslib.Complexity.shearStepNat_eq`: exact step agreement with `(shearTranslation (2 ^ h)).lazy`.
* `Cslib.Complexity.computableInPolyTime_expanderWalkAcceptCount`,
  `Cslib.Complexity.computableInPolyTime_expanderWalkAny`,
  `Cslib.Complexity.computableInPolyTime_expanderWalkMajority`: native `MultiTapeTM` polynomial-time
  certificates.
* `Cslib.Complexity.PromiseProblem.SolvesWithOneSidedError.expanderWalk`,
  `Cslib.Complexity.mem_PromiseRP_iff_exists_additiveRandomness`,
  `Cslib.Complexity.mem_RP_iff_exists_additiveRandomness`: AKS / Impagliazzo–Zuckerman
  additive-randomness one-sided error reduction for `PromiseRP` and `RP`.
* `Cslib.Complexity.BoundedErrorAt.expanderWalk`,
  `Cslib.Complexity.PromiseProblem.SolvesWithBoundedError.expanderWalk`,
  `Cslib.Complexity.mem_PromiseBPP_iff_exists_additiveRandomness`,
  `Cslib.Complexity.mem_BPP_iff_exists_additiveRandomness`: Cohen–Wigderson /
  Impagliazzo–Zuckerman / Gillman additive-randomness error reduction for `PromiseBPP` and `BPP`.

## References

* [M. Ajtai, J. Komlós, E. Szemerédi, *Deterministic Simulation in LOGSPACE*,
  STOC 1987][AjtaiKomlosSzemeredi1987]
* [A. Cohen, A. Wigderson, *Dispersers, Deterministic Amplification, and Weak Random Sources*,
  FOCS 1989][CohenWigderson1989]
* [R. Impagliazzo, D. Zuckerman, *How to Recycle Random Bits*, FOCS 1989][ImpagliazzoZuckerman1989]
* [D. Gillman, *A Chernoff Bound for Random Walks on Expander Graphs*,
  SIAM J. Comput. 1998][Gillman1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
-/

public section

namespace Cslib.Complexity

open Finset Cslib.RotationMap Turing.MultiTapeTM

/-- Walk steps per unit of one-sided error exponent: with lazy shear-translation spectral gap
`1 - λ ≥ 1 / 8192` and yes-density `≥ 1 / 2`, taking `16384 * q(n)` walk steps makes the hitting
failure probability at most `(1 - 1 / 16384) ^ (16384 * q(n)) ≤ exp (-q(n)) ≤ 2 ^ (-q(n))`. -/
@[expose] def expanderRpStepFactor : ℕ := 16384

/-- Walk steps per unit of `q(n) + 1` for two-sided error reduction: with `1 - λ ≥ 1 / 8192`,
deviation `δ = 1 / 8 < 1 / 6`, and denominator `36` in the expander Chernoff bound
(`Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_dens_gt_le`), taking
`8192 * 64 * 36 * (q(n) + 1)` walk steps gives error at most
`2 * exp (-(q(n) + 1)) ≤ 2 ^ (-q(n))`. -/
@[expose] def expanderBppStepFactor : ℕ := 18874368

/-! ### Division-free transition on `ZMod (2 ^ h) × ZMod (2 ^ h)` -/

/-- Division-free single step of `(shearTranslation M).lazy` on canonical representatives
`(x, y) ∈ {0, …, M - 1}²`, reading the `4`-bit edge label from `e` (defaulting missing bits to
`false`). -/
@[expose] def shearStepNat (M : ℕ) (v : ℕ × ℕ) (e : List Bool) : ℕ × ℕ :=
  let (x, y) := v
  let b₀ := e.getD 0 false
  let b₁ := e.getD 1 false
  let b₂ := e.getD 2 false
  let b₃ := e.getD 3 false
  if b₀ then (x, y)
  else if !b₂ then
    if !b₃ then
      if !b₁ then (if x + y < M then x + y else x + y - M, y)
      else (if x < y then x + M - y else x - y, y)
    else
      if !b₁ then (x, if y + x < M then y + x else y + x - M)
      else (x, if y < x then y + M - x else y - x)
  else
    if !b₃ then
      if !b₁ then (if x + 1 < M then x + 1 else 0, y)
      else (if 0 < x then x - 1 else M - 1, y)
    else
      if !b₁ then (x, if y + 1 < M then y + 1 else 0)
      else (x, if 0 < y then y - 1 else M - 1)

private theorem shearStepNat_lt {M : ℕ} (hM : 0 < M) {v : ℕ × ℕ} (hv₁ : v.1 < M) (hv₂ : v.2 < M)
    (e : List Bool) :
    (shearStepNat M v e).1 < M ∧ (shearStepNat M v e).2 < M := by
  rcases v with ⟨x, y⟩
  dsimp only [shearStepNat]
  split_ifs <;> exact ⟨by omega, by omega⟩

/-- `shearStepNat` computes the exact canonical coordinates of a single neighbor step in
`(shearTranslation n).lazy` under the `4`-bit label encoding `lazyShearEdgeEquiv`. -/
theorem shearStepNat_eq (n : ℕ) [NeZero n] (v : ZMod n × ZMod n) (u : BitString 4) :
    shearStepNat n (v.1.val, v.2.val) (List.ofFn u) =
      (((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).1.val,
        ((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).2.val) := by
  have hlt := shearStepNat_lt (v := (v.1.val, v.2.val)) (NeZero.pos n)
    v.1.val_lt v.2.val_lt (List.ofFn u)
  suffices h : ((shearStepNat n (v.1.val, v.2.val) (List.ofFn u)).1 : ZMod n) =
        ((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).1 ∧
      ((shearStepNat n (v.1.val, v.2.val) (List.ofFn u)).2 : ZMod n) =
        ((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).2 from
    Prod.ext (by rw [← h.1, ZMod.val_natCast_of_lt hlt.1])
      (by rw [← h.2, ZMod.val_natCast_of_lt hlt.2])
  have hadd (a b : ZMod n) :
      ((if a.val + b.val < n then a.val + b.val else a.val + b.val - n : ℕ) : ZMod n) = a + b :=
    if h : a.val + b.val < n then by simp [h]
    else by simp [h, Nat.cast_sub (Nat.le_of_not_lt h)]
  have hsub (a b : ZMod n) :
      ((if a.val < b.val then a.val + n - b.val else a.val - b.val : ℕ) : ZMod n) = a + -b :=
    if h : a.val < b.val then by
      simp [h, Nat.cast_sub (b.val_lt.le.trans (Nat.le_add_left n _)), sub_eq_add_neg]
    else by simp [h, Nat.cast_sub (Nat.le_of_not_lt h), sub_eq_add_neg]
  have hinc (a : ZMod n) : ((if a.val + 1 < n then a.val + 1 else 0 : ℕ) : ZMod n) = a + 1 :=
    if h : a.val + 1 < n then by simp [h]
    else by simpa [h, le_antisymm (not_lt.mp h) a.val_lt] using (ZMod.natCast_self n).symm
  have hdec (a : ZMod n) :
      (if a = 0 then ((n - 1 : ℕ) : ZMod n) else ((a.val - 1 : ℕ) : ZMod n)) = a + -1 :=
    if h : a = 0 then by simp [h, Nat.cast_sub (NeZero.pos n), sub_eq_add_neg]
    else by simp [h, Nat.cast_sub (Nat.pos_of_ne_zero (n := a.val) fun hv =>
      h ((ZMod.natCast_zmod_val a).symm.trans (by simp [hv]))), sub_eq_add_neg]
  rcases v with ⟨x, y⟩
  dsimp only [shearStepNat, lazyShearEdgeEquiv, Equiv.coe_fn_mk]
  cases h0 : u 0
  · cases h2 : u 2 <;> cases h3 : u 3 <;> cases h1 : u 1 <;>
      simp [h0, h1, h2, h3, shearTranslation, shearTranslationMove, shearFst_symm, shearSnd_symm,
        hadd, hsub, hinc, hdec]
  · simp [h0]

/-! ### Bit-level vertex projection and expander-walk verifiers -/

private def vertexToCoins (m h : ℕ) (v : ℕ × ℕ) : List Bool :=
  (BitString.lowBits h v.1 ++ BitString.lowBits h v.2).take m

private def walkStep {α : Type} (V : α × List Bool → Bool) (par : (α × ℕ) × (ℕ × ℕ))
    (state : (ℕ × ℕ) × ℕ) (edge : List Bool) : (ℕ × ℕ) × ℕ :=
  let ((a, m), (h, M)) := par
  let (v, cnt) := state
  let v' := shearStepNat M v edge
  (v', cnt + (V (a, vertexToCoins m h v')).toNat)

/-- Number of accepting vertices along the `t(n)`-step lazy shear-translation walk of `V` on
`x = (a, r)`, where `n = (enc a).length`, `m = p(n)`, and `h = (m + 1) / 2`. The start vertex is
decoded from the first `2 * h` bits of `r` and the `t(n)` `4`-bit edge labels from `r.drop (2 * h)`;
all `t(n) + 1` visited vertices are evaluated by `V` on their `m`-bit projections. -/
def expanderWalkAcceptCount {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : ℕ :=
  let (a, r) := x
  let n := (enc a).length
  let m := p.eval n
  let h := (m + 1) / 2
  let M := 2 ^ h
  let v₀ := (BitString.binaryValue (BitString.listRow h 0 r).reverse,
    BitString.binaryValue (BitString.listRow h 1 r).reverse)
  let c₀ := (V (a, (BitString.lowBits h v₀.1 ++ BitString.lowBits h v₀.2).take m)).toNat
  let edges := BitString.listRows (t.eval n) 4 (r.drop (2 * h))
  let step := fun (state : (ℕ × ℕ) × ℕ) (edge : List Bool) =>
    let (v, cnt) := state
    let v' := shearStepNat M v edge
    (v', cnt + (V (a, (BitString.lowBits h v'.1 ++ BitString.lowBits h v'.2).take m)).toNat)
  (edges.foldl step (v₀, c₀)).2

/-- Disjunction of `V` over the `t(n) + 1` vertices of a `t(n)`-step walk on
`(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy`. -/
def expanderWalkAny {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  decide (0 < expanderWalkAcceptCount enc t p V x)

/-- Strict majority of `V` over the `t(n) + 1` vertices of a `t(n)`-step walk on
`(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy`. -/
def expanderWalkMajority {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  decide (t.eval (enc x.1).length + 1 < 2 * expanderWalkAcceptCount enc t p V x)

/-! ### Polynomial-time certificates on native `MultiTapeTM` -/

@[fun_prop]
private theorem computableInPolyTime_shearStepNat {β : Type} {encIn : β ↪ List Bool}
    {fM : β → ℕ} {fv : β → ℕ × ℕ} {fe : β → List Bool}
    (hM : ComputableInPolyTime fM encIn encNat)
    (hv : ComputableInPolyTime fv encIn (encProd encNat encNat))
    (he : ComputableInPolyTime fe encIn encBits) :
    ComputableInPolyTime (fun b => shearStepNat (fM b) (fv b) (fe b)) encIn
      (encProd encNat encNat) := by
  polytime [shearStepNat]

@[fun_prop]
private theorem computableInPolyTime_vertexToCoins {β : Type} {encIn : β ↪ List Bool}
    {fm fh : β → ℕ} {fv : β → ℕ × ℕ} (hm : ComputableInPolyTime fm encIn encUnary)
    (hh : ComputableInPolyTime fh encIn encUnary)
    (hv : ComputableInPolyTime fv encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun b => vertexToCoins (fm b) (fh b) (fv b)) encIn encBits := by
  polytime [vertexToCoins]

private theorem computableInPolyTime_walkStep {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    let encP := encProd (encProd enc encUnary) (encProd encUnary encNat)
    let encS := encProd (encProd encNat encNat) encUnary
    ComputableInPolyTime
      (fun q : (((α × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × List Bool =>
        let ((par, state), edge) := q; walkStep V par state edge)
      (encProd (encProd encP encS) encBits) encS := by
  intro encP encS
  polytime [walkStep]

private theorem foldl_walkStep_invariant {α : Type} (V : α × List Bool → Bool) (a : α)
    (m h : ℕ) (edges : List (List Bool)) (v : ℕ × ℕ) (c : ℕ)
    (hv₁ : v.1 < 2 ^ h) (hv₂ : v.2 < 2 ^ h) :
    let (v', c') := edges.foldl (walkStep V ((a, m), (h, 2 ^ h))) (v, c)
    v'.1 < 2 ^ h ∧ v'.2 < 2 ^ h ∧ c' ≤ c + edges.length := by
  induction edges generalizing v c with
  | nil => exact ⟨hv₁, hv₂, by simp⟩
  | cons edge rest ih =>
    have hstep := shearStepNat_lt (Nat.two_pow_pos h) hv₁ hv₂ edge
    obtain ⟨hv1', hv2', hc'⟩ := ih _ _ hstep.1 hstep.2
    have := Bool.toNat_le (V (a, vertexToCoins m h (shearStepNat (2 ^ h) v edge)))
    simp only [List.foldl_cons, walkStep, List.length_cons] at *
    exact ⟨hv1', hv2', by omega⟩

private theorem binaryValue_listRow_reverse_lt (h i : ℕ) (r : List Bool) :
    BitString.binaryValue (BitString.listRow h i r).reverse < 2 ^ h := by
  simpa only [List.length_reverse, BitString.length_listRow] using
    BitString.binaryValue_lt_two_pow (BitString.listRow h i r).reverse

private theorem walkStep_foldl_enc_length_le {α : Type} (V : α × List Bool → Bool) (a : α)
    (m h tVal i : ℕ) (r : List Bool) :
    let encS := encProd (encProd encNat encNat) encUnary
    let v₀ := (BitString.binaryValue (BitString.listRow h 0 r).reverse,
      BitString.binaryValue (BitString.listRow h 1 r).reverse)
    let init := (v₀, (V (a, vertexToCoins m h v₀)).toNat)
    let edges := BitString.listRows tVal 4 (r.drop (2 * h))
    (encS ((edges.take i).foldl (walkStep V ((a, m), (h, 2 ^ h))) init)).length ≤
      6 * h + tVal + 4 := by
  intro encS v₀ init edges
  have hinv := foldl_walkStep_invariant V a m h (edges.take i) v₀ init.2
    (binaryValue_listRow_reverse_lt h 0 r) (binaryValue_listRow_reverse_lt h 1 r)
  rcases hst : (edges.take i).foldl (walkStep V ((a, m), (h, 2 ^ h))) init with ⟨⟨vx, vy⟩, vc⟩
  rw [hst] at hinv
  dsimp only at hinv
  have := length_encNat_le_of_lt_two_pow hinv.1
  have := length_encNat_le_of_lt_two_pow hinv.2.1
  have := Bool.toNat_le (V (a, vertexToCoins m h v₀))
  have : (edges.take i).length ≤ tVal := by simp [edges]
  simp only [encS, length_encProd, encUnary_apply, List.length_replicate, init] at hinv ⊢
  omega

/-- Counting accepting vertices along an expander walk of polynomial length takes polynomial time
whenever the base verifier `V` does. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkAcceptCount {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkAcceptCount enc t p V) (encProd enc encBits) encUnary := by
  let mFn (x : α × List Bool) := p.eval (enc x.1).length
  let hFn (x : α × List Bool) := (mFn x + 1) / 2
  let tFn (x : α × List Bool) := t.eval (enc x.1).length
  exact (ComputableInPolyTime.foldlWith (encA := encBits) (encL := encList encBits)
    (encB := encProd (encProd encNat encNat) encUnary)
    (encP := encProd (encProd enc encUnary) (encProd encUnary encNat))
    (by polytime [mFn, hFn]) (by polytime [tFn, hFn, mFn])
    (by polytime [mFn, hFn]) (computableInPolyTime_walkStep hV)
    (show ComputableInPolyTime (fun x => 6 * hFn x + tFn x + 4) (encProd enc encBits) encUnary by
      dsimp only [hFn, mFn, tFn]
      polytime).polyBounded
    fun x i _ => walkStep_foldl_enc_length_le V x.1 (mFn x) (hFn x) (tFn x) i x.2).snd'.of_enc_eq
    fun ⟨_, _⟩ => rfl

/-- Disjunction of a polynomial-time verifier along an expander walk is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkAny {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkAny enc t p V) (encProd enc encBits) encBool := by
  polytime [expanderWalkAny]

/-- Strict majority of a polynomial-time verifier along an expander walk is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkMajority {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkMajority enc t p V) (encProd enc encBits) encBool := by
  polytime [expanderWalkMajority]

/-! ### Exact equivalence between bit tapes and expander walks -/

private abbrev LazyShearEdge := (Fin 4 × Bool) ⊕ (Fin 4 × Bool)

private def zmodEquivFin (h : ℕ) : ZMod (2 ^ h) ≃ Fin (2 ^ h) where
  toFun a := ⟨a.val, a.val_lt⟩
  invFun k := (k.val : ZMod (2 ^ h))
  left_inv a := ZMod.natCast_zmod_val a
  right_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)

private def zmodEquivBitString (h : ℕ) : ZMod (2 ^ h) ≃ BitString h :=
  (zmodEquivFin h).trans (BitString.equivFin h).symm

private theorem ofFn_zmodEquivBitString (h : ℕ) (a : ZMod (2 ^ h)) :
    List.ofFn (zmodEquivBitString h a) = BitString.lowBits h a.val := by
  simpa only [zmodEquivBitString, zmodEquivFin, Equiv.trans_apply, Equiv.coe_fn_mk] using
    (BitString.lowBits_eq_ofFn_equivFin_symm h ⟨a.val, a.val_lt⟩).symm

private def vertexEquivBitString (h : ℕ) : (ZMod (2 ^ h) × ZMod (2 ^ h)) ≃ BitString (h + h) :=
  ((zmodEquivBitString h).prodCongr (zmodEquivBitString h)).trans (Fin.appendEquiv h h)

private theorem ofFn_vertexEquivBitString (h : ℕ) (v : ZMod (2 ^ h) × ZMod (2 ^ h)) :
    List.ofFn (vertexEquivBitString h v) =
      BitString.lowBits h v.1.val ++ BitString.lowBits h v.2.val := by
  rcases v with ⟨a, b⟩
  change List.ofFn (Fin.append (zmodEquivBitString h a) (zmodEquivBitString h b)) = _
  rw [List.ofFn_fin_append, ofFn_zmodEquivBitString, ofFn_zmodEquivBitString]

private def walkTapeEquiv (h t : ℕ) :
    BitString (2 * h + 4 * t) ≃ (ZMod (2 ^ h) × ZMod (2 ^ h)) × (Fin t → LazyShearEdge) :=
  (Equiv.arrowCongr (finCongr (by omega : 2 * h + 4 * t = (h + h) + t * 4))
      (Equiv.refl Bool)).trans
    ((Fin.appendEquiv (h + h) (t * 4)).symm.trans
      ((vertexEquivBitString h).symm.prodCongr
        (BitString.blocksEquiv.trans
          (Equiv.arrowCongr (Equiv.refl (Fin t)) lazyShearEdgeEquiv))))

private theorem ofFn_walkTapeEquiv_symm (h t : ℕ)
    (v : ZMod (2 ^ h) × ZMod (2 ^ h)) (edges : Fin t → LazyShearEdge) :
    List.ofFn ((walkTapeEquiv h t).symm (v, edges)) =
      (BitString.lowBits h v.1.val ++ BitString.lowBits h v.2.val) ++
        (List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i))).flatten := by
  rw [← BitString.ofFn_blocksEquiv_symm, ← ofFn_vertexEquivBitString, ← List.ofFn_fin_append]
  exact List.ext_getElem (by simp; omega) fun i _ _ => by
    simp only [List.getElem_ofFn]
    rfl

private theorem foldl_walkStep_eq {α : Type} (V : α × List Bool → Bool) (a : α) (m h : ℕ) :
    ∀ (t : ℕ) (v₀ : ZMod (2 ^ h) × ZMod (2 ^ h)) (edges : Fin t → LazyShearEdge) (c₀ : ℕ),
      (List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i))).foldl
          (walkStep V ((a, m), (h, 2 ^ h))) ((v₀.1.val, v₀.2.val), c₀) =
        ((((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) t).1.val,
          ((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) t).2.val),
         c₀ + ((Finset.range t).filter fun i =>
           V (a, vertexToCoins m h
             (((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) (i + 1)).1.val,
              ((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) (i + 1)).2.val)) = true).card)
  | 0, _, _, _ => by simp
  | t + 1, v₀, edges, c₀ => by
    let G := (shearTranslation (2 ^ h)).lazy
    let v₁ := G.neighbor v₀ (edges 0)
    have hstep0 : shearStepNat (2 ^ h) (v₀.1.val, v₀.2.val)
        (List.ofFn (lazyShearEdgeEquiv.symm (edges 0))) = (v₁.1.val, v₁.2.val) := by
      simpa only [Equiv.apply_symm_apply] using
        shearStepNat_eq (2 ^ h) v₀ (lazyShearEdgeEquiv.symm (edges 0))
    have htail (k : ℕ) : G.walkAt (v₀, edges) (k + 1) = G.walkAt (v₁, Fin.tail edges) k := by
      simpa only [Fin.cons_self_tail] using G.walkAt_cons_succ v₀ (edges 0) (Fin.tail edges) k
    rw [List.ofFn_succ, List.foldl_cons]
    simp only [walkStep, hstep0]
    rw [show (List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i.succ))) =
      List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (Fin.tail edges i)) from rfl,
      foldl_walkStep_eq]
    refine Prod.ext (by simp only [G, htail]) ?_
    simp only [Finset.card_filter, Finset.sum_range_succ', G, htail, walkAt_zero]
    by_cases hv : V (a, vertexToCoins m h (v₁.1.val, v₁.2.val)) = true <;> simp [hv]
    omega

private theorem listRow_vertex_prefix (h : ℕ) (v₀ : ZMod (2 ^ h) × ZMod (2 ^ h))
    (rest : List Bool) :
    let w := BitString.lowBits h v₀.1.val ++ BitString.lowBits h v₀.2.val ++ rest
    BitString.binaryValue (BitString.listRow h 0 w).reverse = v₀.1.val ∧
      BitString.binaryValue (BitString.listRow h 1 w).reverse = v₀.2.val ∧
      w.drop (2 * h) = rest := by
  have h0 := BitString.length_lowBits h v₀.1.val
  have h1 := BitString.length_lowBits h v₀.2.val
  simp only [BitString.listRow, Nat.zero_mul, Nat.one_mul, List.drop_zero,
    List.append_assoc, List.take_left' h0, List.drop_left' h0, List.take_left' h1,
    ← BitString.lsbValue_eq_binaryValue_reverse, BitString.lsbValue_lowBits v₀.1.val_lt,
    BitString.lsbValue_lowBits v₀.2.val_lt, true_and]
  rw [← List.append_assoc, List.drop_left' (by rw [List.length_append, h0, h1]; omega)]

private theorem listRows_edgeLists_append {tVal : ℕ} (edges : Fin tVal → LazyShearEdge)
    (suffix : List Bool) :
    let edgeLists := List.ofFn fun i : Fin tVal => List.ofFn (lazyShearEdgeEquiv.symm (edges i))
    BitString.listRows tVal 4 (edgeLists.flatten ++ suffix) = edgeLists := by
  intro edgeLists
  refine List.ext_getElem (by simp [edgeLists]) fun i _ hi₂ => ?_
  simpa only [BitString.listRows, List.getElem_map, List.getElem_range, List.flatMap_id,
    id_eq] using BitString.listRow_flatMap_append id edgeLists
      (fun _ hl => by obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hl; exact List.length_ofFn)
      suffix i (by simpa [edgeLists] using hi₂)

private theorem expanderWalkAcceptCount_append {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α)
    (pWalk : (ZMod (2 ^ ((p.eval (enc a).length + 1) / 2)) ×
        ZMod (2 ^ ((p.eval (enc a).length + 1) / 2))) ×
      (Fin (t.eval (enc a).length) → LazyShearEdge))
    (suffix : List Bool) :
    expanderWalkAcceptCount enc t p V
        (a, List.ofFn ((walkTapeEquiv ((p.eval (enc a).length + 1) / 2)
          (t.eval (enc a).length)).symm pWalk) ++ suffix) =
      (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
            (v.1.val, v.2.val)) = true) pWalk := by
  rcases pWalk with ⟨v₀, edges⟩
  obtain ⟨hval0, hval1, hdrop⟩ := listRow_vertex_prefix ((p.eval (enc a).length + 1) / 2) v₀
    ((List.ofFn fun i : Fin (t.eval (enc a).length) =>
      List.ofFn (lazyShearEdgeEquiv.symm (edges i))).flatten ++ suffix)
  rw [ofFn_walkTapeEquiv_symm, List.append_assoc]
  dsimp only [expanderWalkAcceptCount]
  rw [hval0, hval1, hdrop, listRows_edgeLists_append edges suffix]
  change ((List.ofFn fun i : Fin (t.eval (enc a).length) =>
      List.ofFn (lazyShearEdgeEquiv.symm (edges i))).foldl
      (walkStep V ((a, p.eval (enc a).length),
        ((p.eval (enc a).length + 1) / 2, 2 ^ ((p.eval (enc a).length + 1) / 2))))
      ((v₀.1.val, v₀.2.val), (V (a, vertexToCoins _ _ (v₀.1.val, v₀.2.val))).toNat)).2 = _
  rw [foldl_walkStep_eq]
  simp only [visitCount, Finset.card_filter, Finset.sum_range_succ', walkAt_zero, mem_filter,
    mem_univ, true_and]
  by_cases hv : V (a, vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
    (v₀.1.val, v₀.2.val)) = true <;> simp [hv]
  omega

private theorem expanderWalkAcceptCount_ofFn {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α)
    (r : BitString (2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length)) :
    expanderWalkAcceptCount enc t p V (a, List.ofFn r) =
      (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
            (v.1.val, v.2.val)) = true)
        (walkTapeEquiv ((p.eval (enc a).length + 1) / 2) (t.eval (enc a).length) r) := by
  simpa only [Equiv.symm_apply_apply, List.append_nil] using
    expanderWalkAcceptCount_append t p V a (walkTapeEquiv _ _ r) []

private theorem expanderWalkAcceptCount_ofFn_ge {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α) {K : ℕ}
    (hK : 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length ≤ K)
    (r : BitString K) :
    let h := (p.eval (enc a).length + 1) / 2
    let tVal := t.eval (enc a).length
    let L := 2 * h + 4 * tVal
    expanderWalkAcceptCount enc t p V (a, List.ofFn r) =
      (shearTranslation (2 ^ h)).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) h (v.1.val, v.2.val)) = true)
        (walkTapeEquiv h tVal (BitString.ofList L ((List.ofFn r).take L))) := by
  intro h tVal L
  have hr₀ : List.ofFn (BitString.ofList L ((List.ofFn r).take L)) = (List.ofFn r).take L :=
    BitString.ofFn_ofList (by rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left hK)
  have h1 := expanderWalkAcceptCount_append t p V a
    (walkTapeEquiv h tVal (BitString.ofList L ((List.ofFn r).take L))) ((List.ofFn r).drop L)
  rwa [Equiv.symm_apply_apply, hr₀, List.take_append_drop] at h1

private theorem dens_vertex_good {α : Type} (V : α × List Bool → Bool) (a : α) (m h : ℕ)
    (hm : m ≤ h + h) (b : Bool) :
    let B : Finset (ZMod (2 ^ h) × ZMod (2 ^ h)) :=
      Finset.univ.filter fun v => V (a, vertexToCoins m h (v.1.val, v.2.val)) = b
    (dens B : ℝ) =
      ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = b).card : ℝ) /
        (2 ^ m : ℝ) := by
  intro B
  have hcardB : B.card = (Finset.univ.filter fun u : BitString (h + h) =>
      V (a, (List.ofFn u).take m) = b).card :=
    Finset.card_equiv (vertexEquivBitString h) fun v => by
      dsimp only [B]
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, ofFn_vertexEquivBitString, vertexToCoins]
  rw [dens_eq_card_div_card, hcardB, BitString.card_filter_take hm (fun w => V (a, w) = b),
    show Fintype.card (ZMod (2 ^ h) × ZMod (2 ^ h)) = 2 ^ (h + h - m) * 2 ^ m by
      rw [Fintype.card_prod, ZMod.card, ← pow_add, ← pow_add, Nat.sub_add_cancel hm]]
  push_cast
  exact mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (h + h - m) ≠ 0)

/-- Shared lazy shear-translation walk tail wrapper for `PromiseRP` (`d = 0`) and `PromiseBPP`
(`d = 1`) amplification: lifts a walk-space bad event `S` with exponential tail
`dens S ≤ 2 ^ d * exp (-(q(|enc a|) + d))` directly to `ErrorExponentAt enc q P W a b`. -/
private theorem expanderWalk_errorExponentAt_of_tail {α : Type} {enc : α ↪ List Bool}
    {q t p P : Polynomial ℕ} {V W : α × List Bool → Bool} {a : α} {b : Bool}
    (d : ℕ) (pred : ℕ → Bool)
    (hW : ∀ r, W (a, r) = pred (expanderWalkAcceptCount enc t p V (a, r)))
    (hP : 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length ≤
      P.eval (enc a).length)
    (S : Finset ((ZMod (2 ^ ((p.eval (enc a).length + 1) / 2)) ×
        ZMod (2 ^ ((p.eval (enc a).length + 1) / 2))) ×
      (Fin (t.eval (enc a).length) → LazyShearEdge)))
    (hsub :
      let m := p.eval (enc a).length
      let hBit := (m + 1) / 2
      let G := (shearTranslation (2 ^ hBit)).lazy
      let A := Finset.univ.filter fun v : ZMod (2 ^ hBit) × ZMod (2 ^ hBit) =>
        V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true
      (dens A : ℝ) =
        ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = true).card : ℝ) /
          (2 ^ m : ℝ) →
      ∀ pWalk, pred (G.visitCount A pWalk) = !b → pWalk ∈ S)
    (htail :
      let m := p.eval (enc a).length
      let hBit := (m + 1) / 2
      let G := (shearTranslation (2 ^ hBit)).lazy
      let A := Finset.univ.filter fun v : ZMod (2 ^ hBit) × ZMod (2 ^ hBit) =>
        V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true
      (dens A : ℝ) =
        ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = true).card : ℝ) /
          (2 ^ m : ℝ) →
      (1 / 8192 : ℝ) ≤ 1 - G.spectralExpansion →
      (dens S : ℝ) ≤ (2 : ℝ) ^ d * Real.exp (-((q.eval (enc a).length + d : ℕ) : ℝ))) :
    ErrorExponentAt enc q P W a b := by
  let h := (p.eval (enc a).length + 1) / 2
  let tVal := t.eval (enc a).length
  let L := 2 * h + 4 * tVal
  let K := P.eval (enc a).length
  have hdensA := dens_vertex_good V a (p.eval (enc a).length) h (by omega) true
  have hdens : (2 : ℝ) ^ q.eval (enc a).length * (dens S : ℝ) ≤ 1 :=
    ((mul_le_mul_of_nonneg_left
        (htail hdensA (by linarith [spectralExpansion_lazy_shearTranslation_le (2 ^ h)]))
        (by positivity)).trans_eq (by rw [← mul_assoc, ← pow_add])).trans
      ((mul_le_mul_of_nonneg_right (Real.two_pow_le_exp _) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]))
  have htake : (Finset.univ.filter fun r : BitString K => W (a, List.ofFn r) = !b).card =
      2 ^ (K - L) * (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card := by
    rw [← BitString.card_filter_take hP (fun w => W (a, w) = !b)]
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    have hr₀ : List.ofFn (BitString.ofList L ((List.ofFn r).take L)) = (List.ofFn r).take L :=
      BitString.ofFn_ofList (by rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left hP)
    rw [hW, hW, expanderWalkAcceptCount_ofFn_ge t p V a hP r, ← hr₀,
      expanderWalkAcceptCount_ofFn, BitString.ofList_ofFn]
  have hleS :
      (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card ≤ S.card := by
    rw [Finset.card_equiv (walkTapeEquiv h tVal) (t := Finset.univ.filter fun pWalk =>
      W (a, List.ofFn ((walkTapeEquiv h tVal).symm pWalk)) = !b) fun _ => by simp]
    exact Finset.card_le_card fun pWalk hp => hsub hdensA pWalk <| by
      simpa only [mem_filter, mem_univ, true_and, hW, expanderWalkAcceptCount_ofFn, h, tVal,
        Equiv.apply_symm_apply] using hp
  have hnatS : 2 ^ q.eval (enc a).length * S.card ≤ 2 ^ L := by
    rw [dens_eq_card_div_card, ← Fintype.card_congr (walkTapeEquiv h tVal), BitString.card] at hdens
    push_cast at hdens
    exact_mod_cast (show (2 : ℝ) ^ q.eval (enc a).length * S.card ≤ 2 ^ L by
      rwa [← mul_div_assoc, div_le_one (by positivity)] at hdens)
  rw [ErrorExponentAt, htake, mul_left_comm, ← Nat.sub_add_cancel hP, pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hleS).trans hnatS)

private abbrev goodVertexSet {α : Type} (V : α × List Bool → Bool) (a : α) (m hBit : ℕ) :
    Finset (ZMod (2 ^ hBit) × ZMod (2 ^ hBit)) :=
  Finset.univ.filter fun v => V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true

private theorem expanderWalk_tapeLen_le (p q : Polynomial ℕ) (k n : ℕ) :
    2 * ((p.eval n + 1) / 2) + 4 * (Polynomial.C k * q).eval n ≤
      (p + 1 + Polynomial.C (4 * k) * q).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
  grind

/-! ### Additive-randomness expander-walk amplification for `PromiseRP` and `RP` -/

private theorem expanderWalk_rp_yes_tail {hBit qVal tVal : ℕ}
    {A : Finset (ZMod (2 ^ hBit) × ZMod (2 ^ hBit))}
    (htVal : tVal = expanderRpStepFactor * qVal)
    (hdens_half : (1 / 2 : ℝ) ≤ (dens A : ℝ))
    (hgap : (1 / 8192 : ℝ) ≤ 1 - (shearTranslation (2 ^ hBit)).lazy.spectralExpansion) :
    let G := (shearTranslation (2 ^ hBit)).lazy
    let S := Finset.univ.filter fun pWalk :
        (ZMod (2 ^ hBit) × ZMod (2 ^ hBit)) × (Fin tVal → LazyShearEdge) =>
      ∀ i ≤ tVal, G.walkAt pWalk i ∉ A
    (dens S : ℝ) ≤ (2 : ℝ) ^ 0 * Real.exp (-((qVal + 0 : ℕ) : ℝ)) := by
  intro G S
  have h1 : (dens A : ℝ) ≤ 1 := by exact_mod_cast dens_le_one (s := A)
  have hpow : (1 - (1 - G.spectralExpansion) * (dens A : ℝ)) ^ tVal ≤
      Real.exp (-((qVal : ℕ) : ℝ)) :=
    Real.one_sub_pow_le_exp (by nlinarith [G.spectralExpansion_nonneg]) <| by
      have : (1 / 16384 : ℝ) ≤ (1 - G.spectralExpansion) * (dens A : ℝ) := by nlinarith
      rw [htVal, expanderRpStepFactor, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith
  simpa only [pow_zero, one_mul, add_zero] using
    (G.dens_filter_forall_walkAt_notMem_le A tVal).trans
    ((mul_le_mul (by linarith : (1 : ℝ) - dens A ≤ 1) hpow
      (pow_nonneg (by nlinarith [G.spectralExpansion_nonneg]) _) zero_le_one).trans_eq (one_mul _))

/-- **Randomness-efficient one-sided error amplification** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989], [HooryLinialWigderson2006]): walking for
`expanderRpStepFactor * q(n)` steps on `(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy` reduces
the one-sided error of `V` to at most `2 ^ (-q(n))` using only `p(n) + 1 + 65536 * q(n)` random
bits (additive in `q(n)` rather than multiplicative `q(n) * p(n)`). -/
theorem PromiseProblem.SolvesWithOneSidedError.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {Q : PromiseProblem α}
    (h : Q.SolvesWithOneSidedError enc p V) (q : Polynomial ℕ) :
    Q.SolvesWithOneSidedErrorExponent enc q
      (p + 1 + Polynomial.C (4 * expanderRpStepFactor) * q)
      (expanderWalkAny enc (Polynomial.C expanderRpStepFactor * q) p V) := by
  intro a
  have hP := expanderWalk_tapeLen_le p q expanderRpStepFactor (enc a).length
  let A := goodVertexSet V a (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
  refine ⟨fun ha => expanderWalk_errorExponentAt_of_tail 0 (fun c => decide (0 < c)) (fun _ => rfl)
      hP (Finset.univ.filter fun pWalk =>
        ∀ i ≤ (Polynomial.C expanderRpStepFactor * q).eval (enc a).length,
          (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy.walkAt pWalk i ∉ A)
      (fun _ pWalk hp => by
        rw [Bool.not_true, decide_eq_false_iff_not, not_lt, Nat.le_zero, visitCount,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          fun i hi => hp (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩)
      (fun hdensA hgap => expanderWalk_rp_yes_tail (by simp) (by
        rw [hdensA, div_le_div_iff₀ (by norm_num) (by positivity)]
        cast_linarith [show 2 ^ p.eval (enc a).length ≤
          2 * (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
          V (a, List.ofFn r) = true).card from (h a).1 ha]) hgap), fun ha r => ?_⟩
  have hAempty : A = ∅ := Finset.filter_eq_empty_iff.2 fun v _ => by
    have hlen : (vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
        (v.1.val, v.2.val)).length = p.eval (enc a).length := by simp [vertexToCoins]; omega
    simpa [BitString.ofFn_ofList hlen] using
      (h a).2 ha (BitString.ofList _ (vertexToCoins (p.eval (enc a).length)
        ((p.eval (enc a).length + 1) / 2)
        (v.1.val, v.2.val)))
  rw [expanderWalkAny, expanderWalkAcceptCount_ofFn_ge _ p V a hP r]
  change decide (0 < (shearTranslation _).lazy.visitCount A _) = false
  simp [hAempty]

/-- **Additive-randomness characterization of `PromiseRP`** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989]): a promise problem lies in `PromiseRP` if and only if there exist a
base randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `Q` is solved in polynomial time with one-sided error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_PromiseRP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseRP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          Q.SolvesWithOneSidedErrorExponent enc q (p + Polynomial.C C * q) V :=
  ⟨fun ⟨p, V, hV, h⟩ => ⟨p + 1, 4 * expanderRpStepFactor, fun q =>
      ⟨expanderWalkAny enc (Polynomial.C expanderRpStepFactor * q) p V,
        computableInPolyTime_expanderWalkAny hV _ _, h.expanderWalk q⟩⟩,
    fun ⟨p, C, h⟩ => let ⟨V, hV, h1⟩ := h 1
      ⟨p + Polynomial.C C * 1, V, hV, h1.solvesWithOneSidedError fun _ => by simp⟩⟩

/-- **Additive-randomness characterization of `RP`** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989]): a decision problem lies in `RP` if and only if there exist a base
randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `A` is decided in polynomial time with one-sided error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_RP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ RP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          DecidesWithOneSidedErrorExponent enc q (p + Polynomial.C C * q) V A :=
  mem_PromiseRP_iff_exists_additiveRandomness (Q := PromiseProblem.ofSet A)

/-! ### Additive-randomness expander-walk amplification for `PromiseBPP` and `BPP` -/

private theorem expanderWalk_bpp_deviation_of_wrong {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} {b : Bool}
    (h : BoundedErrorAt enc p V a b) {tVal c : ℕ} {d : ℝ}
    (hd : d = ((Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
        V (a, List.ofFn r) = true).card : ℝ) / (2 ^ p.eval (enc a).length : ℝ))
    (hp : decide (tVal + 1 < 2 * c) = !b) :
    (1 / 8 : ℝ) < |(c : ℝ) / ((tVal : ℝ) + 1) - d| := by
  cases b
  · rw [Bool.not_false, decide_eq_true_iff] at hp
    have : (1 / 2 : ℝ) < (c : ℝ) / ((tVal : ℝ) + 1) :=
      (div_lt_div_iff₀ (by norm_num) (by positivity)).2 (by cast_linarith)
    have : d ≤ 1 / 3 := hd ▸ (div_le_div_iff₀ (by positivity) (by norm_num)).2
      (by cast_linarith [show 3 * (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
        V (a, List.ofFn r) = true).card ≤ 2 ^ p.eval (enc a).length from
          boundedErrorAt_false_iff.1 h])
    exact (by linarith : (1 / 8 : ℝ) < (c : ℝ) / ((tVal : ℝ) + 1) - d).trans_le (le_abs_self _)
  · rw [Bool.not_true, decide_eq_false_iff_not, not_lt] at hp
    have : (c : ℝ) / ((tVal : ℝ) + 1) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by cast_linarith)
    have : (2 / 3 : ℝ) ≤ d := hd ▸ (div_le_div_iff₀ (by norm_num) (by positivity)).2
      (by cast_linarith [show 2 * 2 ^ p.eval (enc a).length ≤
        3 * (Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
        V (a, List.ofFn r) = true).card from boundedErrorAt_true_iff.1 h])
    exact (by linarith : (1 / 8 : ℝ) < d - (c : ℝ) / ((tVal : ℝ) + 1)).trans_le
      (abs_sub_comm ((c : ℝ) / ((tVal : ℝ) + 1)) d ▸ le_abs_self _)

/-- **Per-instance randomness-efficient bounded-error amplification** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998], [HooryLinialWigderson2006]): taking the strict majority
over `expanderBppStepFactor * (q(n) + 1) + 1` vertices of a lazy shear-translation walk reduces
error from `1 / 3` to at most `2 ^ (-q(n))` using only
`p(n) + 1 + 4 * expanderBppStepFactor * (q(n) + 1)` random bits. -/
theorem BoundedErrorAt.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} {b : Bool}
    (h : BoundedErrorAt enc p V a b) (q : Polynomial ℕ) :
    ErrorExponentAt enc q
      (p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1))
      (expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V) a b := by
  let tVal := (Polynomial.C expanderBppStepFactor * (q + 1)).eval (enc a).length
  let G := (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy
  let B := goodVertexSet V a (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
  refine expanderWalk_errorExponentAt_of_tail 1 (fun c => decide (tVal + 1 < 2 * c))
    (fun _ => rfl) (expanderWalk_tapeLen_le p (q + 1) expanderBppStepFactor (enc a).length)
    (Finset.univ.filter fun pWalk =>
      (1 / 8 : ℝ) < |(G.visitCount B pWalk : ℝ) / ((tVal : ℝ) + 1) - (dens B : ℝ)|)
    (fun hdensB _ hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      expanderWalk_bpp_deviation_of_wrong h hdensB hp⟩) (fun _ hgap => ?_)
  have : (tVal : ℝ) = 18874368 * ((q.eval (enc a).length + 1 : ℕ) : ℝ) := by
    simp [tVal, expanderBppStepFactor]
  simpa only [pow_one] using
    (G.dens_filter_abs_visitCount_div_sub_dens_gt_le B (δ := (1 / 8 : ℝ)) (by norm_num) tVal).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))

/-- **Randomness-efficient bounded-error amplification for promise problems**
([CohenWigderson1989], [ImpagliazzoZuckerman1989], [Gillman1998]): strict majority over
`expanderBppStepFactor * (q(n) + 1) + 1` vertices of a lazy shear-translation walk achieves
`2 ^ (-q(n))` error using only `p(n) + 1 + 4 * expanderBppStepFactor * (q(n) + 1)` random bits. -/
theorem PromiseProblem.SolvesWithBoundedError.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {Q : PromiseProblem α}
    (h : Q.SolvesWithBoundedError enc p V) (q : Polynomial ℕ) :
    Q.SolvesWithErrorExponent enc q
      (p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1))
      (expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V) :=
  fun a => ⟨fun ha => ((h a).1 ha).expanderWalk q, fun ha => ((h a).2 ha).expanderWalk q⟩

/-- **Additive-randomness characterization of `PromiseBPP`** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998]): a promise problem lies in `PromiseBPP` if and only if
there exist a base randomness polynomial `p` and a constant `C` (independent of `q`) such that for
every error-exponent polynomial `q`, `Q` is solved in polynomial time with error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_PromiseBPP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseBPP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          Q.SolvesWithErrorExponent enc q (p + Polynomial.C C * q) V :=
  ⟨fun ⟨p, V, hV, h⟩ => ⟨p + 1 + Polynomial.C (4 * expanderBppStepFactor),
      4 * expanderBppStepFactor, fun q =>
      ⟨expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V,
        computableInPolyTime_expanderWalkMajority hV _ _,
        (show p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1) =
            p + 1 + Polynomial.C (4 * expanderBppStepFactor) +
              Polynomial.C (4 * expanderBppStepFactor) * q by ring) ▸ h.expanderWalk q⟩⟩,
    fun ⟨p, C, h⟩ => let ⟨V, hV, h2⟩ := h 2
      ⟨p + Polynomial.C C * 2, V, hV, h2.solvesWithBoundedError fun _ => by simp⟩⟩

/-- **Additive-randomness characterization of `BPP`** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998]): a decision problem lies in `BPP` if and only if there
exist a base randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `A` is decided in polynomial time with error at most `2 ^ (-q(n))`
using only `p(n) + C * q(n)` random bits. -/
theorem mem_BPP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ BPP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          DecidesWithErrorExponent enc q (p + Polynomial.C C * q) V A :=
  mem_PromiseBPP_iff_exists_additiveRandomness (Q := PromiseProblem.ofSet A)

end Cslib.Complexity
