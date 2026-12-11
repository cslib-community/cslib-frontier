/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.KRW
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Communication.KRWCommon
import CslibFrontier.Computability.Communication.UniversalRelation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplexor Relation `MuxRel`, Shared-Table Composition, and Meir's Completeness Reduction

Formalizes Or Meir's multiplexor relaxation of the Karchmer–Raz–Wigderson (KRW) program [Meir2020]:

* `MuxRel n` asks Alice (`(T, x)` with `tableFn n T x = true`) and Bob (`(T', y)` with
  `tableFn n T' y = false`) to output `j : Fin n` with `DiffersAt x y j` whenever `T = T'`.
  We prove `n - Nat.clog 2 (3 * n) ≤ CC(MuxRel n) ≤ n - 1 + Nat.clog 2 n` (for `n ≥ M₀`).
* `KWMuxCompose f n` composes `KW_f` with `MuxRel n` under a shared `n`-bit truth table `T`,
  bounded above by `formulaDepth (sharedMuxCompose f n)` and bounded below by both
  `formulaDepth f` and `CC(MuxRel n)` via direct outer/inner embeddings.
* Constructing an explicit multi-tape polynomial-time language `muxIterLang ∈ P encBits`
  evaluating `k`-fold `sharedMuxCompose`, we prove Meir's completeness theorem:
  `WeakMuxKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1`.

## Main definitions

* `Cslib.Communication.MuxRel`, `Cslib.Communication.KWMuxCompose`,
  `Cslib.Communication.sharedMuxCompose`, `Cslib.Communication.muxIterArity`,
  `Cslib.Communication.muxIterFn`, `Cslib.Communication.muxIterBlockSize`,
  `Cslib.Communication.muxIterDepthParam`, `Cslib.Communication.muxIterSlice`,
  `Cslib.Communication.muxIterLang`, `Cslib.Communication.WeakMuxKRWConjecture`: Meir's multiplexor
  relation, iterated polynomial-time language, and weak multiplexor KRW hypothesis [Meir2020].

## Main results

* `Cslib.Communication.ecomplexity_muxRel_le`,
  `Cslib.Communication.formulaDepth_le_ecomplexity_muxRel`,
  `Cslib.Communication.exists_sub_clog_le_ecomplexity_muxRel`: tight upper and Shannon lower bounds
  for `MuxRel n`.
* `Cslib.Communication.ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose`,
  `Cslib.Communication.formulaDepth_le_ecomplexity_kwMuxCompose`,
  `Cslib.Communication.ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective`: outer/inner
  composition bounds and shared-table upper bound for `KWMuxCompose f n`.
* `Cslib.Communication.muxIterLang_mem_P`,
  `Cslib.Communication.muxIterLang_notMem_NC_one_of_weakMuxKRW`,
  `Cslib.Communication.exists_mem_P_notMem_NC_one_of_weakMuxKRW`: polynomial-time uniformity and
  Meir's completeness reduction to `P ⊄ NC¹` [Meir2020].

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [O. Meir, *Toward Better Depth Lower Bounds: Two Results on the Multiplexor Relation*][Meir2020]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.BooleanFunction Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM
open scoped Cslib.Circuits

section Multiplexor

/-- **Multiplexor Karchmer–Wigderson relation `MuxRel n`** [Meir2020]: Alice holds `(T, x)` and Bob
holds `(T', y)`. Under the promise `T = T'`, `tableFn n T x = true`, and `tableFn n T' y = false`,
they must output a coordinate `j : Fin n` where `x j ≠ y j`. -/
def MuxRel (n : ℕ) (a b : BitString (2 ^ n) × BitString n) (j : Fin n) : Prop :=
  (a.1 = b.1 ∧ tableFn n a.1 a.2 = true ∧ tableFn n b.1 b.2 = false) → DiffersAt a.2 b.2 j

@[simp] theorem muxRel_iff {n : ℕ} {a b : BitString (2 ^ n) × BitString n} {j : Fin n} :
    MuxRel n a b j ↔
      ((a.1 = b.1 ∧ tableFn n a.1 a.2 = true ∧ tableFn n b.1 b.2 = false) → DiffersAt a.2 b.2 j) :=
  Iff.rfl

/-- Constructive depth upper bound for `MuxRel n` (`1 ≤ n`): ignore `T, T'` and solve
`UniversalRel (Fin n)` on `(x, y)` in at most `n - 1 + Nat.clog 2 n` bits. -/
theorem ecomplexity_muxRel_le {n : ℕ} (hn : 1 ≤ n) :
    Protocol.ecomplexity (MuxRel n) Set.univ Set.univ ≤ ((n - 1 + Nat.clog 2 n : ℕ) : ℕ∞) := by
  let q : Protocol (BitString (2 ^ n) × BitString n) (BitString (2 ^ n) × BitString n) (Fin n) :=
    (universalRelUpperProtocol n hn).comap Prod.snd Prod.snd
  have hq : q.Solves (MuxRel n) Set.univ Set.univ := by
    intro a _ b _
    rw [muxRel_iff]
    rintro ⟨hT, ha, hb⟩
    have hne : a.2 ≠ b.2 := fun heq => by
      rw [hT, heq] at ha
      exact Bool.noConfusion (ha.symm.trans hb)
    simpa only [q, Protocol.run_comap] using
      (universalRel_iff.mp (solves_universalRelUpperProtocol hn a.2 (Set.mem_univ _)
        b.2 (Set.mem_univ _))) hne
  refine (Protocol.ecomplexity_le_depth hq).trans ?_
  exact_mod_cast (Protocol.depth_comap (Prod.snd : BitString (2 ^ n) × BitString n → BitString n)
    Prod.snd _).trans_le (depth_universalRelUpperProtocol_le hn)

/-- Fixing `T = T' = tableOfFn g` embeds `KW_g` directly into `MuxRel n`, so
`formulaDepth g ≤ CC(MuxRel n)` for every `g : BooleanFunction n` (at `n = 0`, no protocol can
output `Fin 0`, so `CC(MuxRel 0) = ⊤`). -/
theorem formulaDepth_le_ecomplexity_muxRel {n : ℕ} (g : BooleanFunction n) :
    (formulaDepth g : ℕ∞) ≤ Protocol.ecomplexity (MuxRel n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, Fin.elim0) (fun _ => false, Fin.elim0))
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [formulaDepth_eq_ecomplexity g]
  refine ecomplexity_le_of_comap_map
    (fun x => (tableOfFn g, x)) (fun y => (tableOfFn g, y)) id fun x hx y hy z hz => ?_
  refine (muxRel_iff.mp (hz trivial trivial)) ⟨rfl, ?_, ?_⟩
  · rw [tableFn_tableOfFn]
    exact hx
  · rw [tableFn_tableOfFn]
    exact hy

/-- Shannon lower bound for `MuxRel n`: for all sufficiently large `n`,
`n - Nat.clog 2 (3 * n) ≤ CC(MuxRel n)`. -/
theorem exists_sub_clog_le_ecomplexity_muxRel :
    ∃ M₀ : ℕ, ∀ n ≥ M₀,
      ((n - Nat.clog 2 (3 * n) : ℕ) : ℕ∞) ≤
        Protocol.ecomplexity (MuxRel n) Set.univ Set.univ := by
  obtain ⟨M₀, hM₀⟩ := exists_hard_function_formulaDepth
  refine ⟨M₀, fun n hn => ?_⟩
  obtain ⟨g, hg⟩ := hM₀ n hn
  have hle : n - Nat.clog 2 (3 * n) ≤ formulaDepth g := by omega
  exact (Nat.cast_le.mpr hle).trans (formulaDepth_le_ecomplexity_muxRel g)

/-- **Shared-table multiplexor composition `KWMuxCompose f n` (`KW_f ⋄_{KRW} MuxRel n`)**
[Meir2020]: Alice holds `(T, X)` and Bob holds `(T', Y)`. Under `T = T'`,
`f (i ↦ tableFn n T (X i)) = true`, and `f (i ↦ tableFn n T' (Y i)) = false`, they must output
`(i, j)` with `DiffersAt (X i) (Y i) j`. -/
def KWMuxCompose {m : ℕ} (f : BooleanFunction m) (n : ℕ)
    (a b : BitString (2 ^ n) × (Fin m → BitString n)) (out : Fin m × Fin n) : Prop :=
  (a.1 = b.1 ∧ f (fun i => tableFn n a.1 (a.2 i)) = true ∧
    f (fun i => tableFn n b.1 (b.2 i)) = false) →
    DiffersAt (a.2 out.1) (b.2 out.1) out.2

@[simp] theorem kwMuxCompose_iff {m : ℕ} {f : BooleanFunction m} {n : ℕ}
    {a b : BitString (2 ^ n) × (Fin m → BitString n)} {out : Fin m × Fin n} :
    KWMuxCompose f n a b out ↔
      ((a.1 = b.1 ∧ f (fun i => tableFn n a.1 (a.2 i)) = true ∧
        f (fun i => tableFn n b.1 (b.2 i)) = false) →
        DiffersAt (a.2 out.1) (b.2 out.1) out.2) :=
  Iff.rfl

/-- Boolean function `sharedMuxCompose f n : BooleanFunction (2 ^ n + m * n)` reading a `2 ^ n`-bit
truth table `T` followed by `m` blocks of `n` bits `X` and evaluating
`f (fun i => tableFn n T (block X i))`. -/
@[expose] def sharedMuxCompose {m : ℕ} (f : BooleanFunction m) (n : ℕ) :
    BooleanFunction (2 ^ n + m * n) :=
  fun w => f fun i => tableFn n (fstBits w) (BitString.block (sndBits w) i)

/-- Evaluating `sharedMuxCompose f n` on `Fin.append T X` applies `tableFn n T` to each `n`-bit
block of `X`. -/
@[simp] theorem sharedMuxCompose_append {m n : ℕ} (f : BooleanFunction m)
    (T : BitString (2 ^ n)) (X : BitString (m * n)) :
    sharedMuxCompose f n (Fin.append T X) = f fun i => tableFn n T (BitString.block X i) := by
  simp only [sharedMuxCompose, fstBits_append, sndBits_append]

/-- Every protocol for `KWMuxCompose f n` reduces to `formulaDepth (sharedMuxCompose f n)`:
restricting the KW protocol of `sharedMuxCompose f n` to equal truth tables `T = T'` forces the
differing bit to lie inside the `m * n`-bit block vector `X`. -/
theorem ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) (f : BooleanFunction m) :
    Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ ≤
      (formulaDepth (sharedMuxCompose f n) : ℕ∞) := by
  have hpos : 0 < 2 ^ n + m * n := Nat.add_pos_left (Nat.pos_of_ne_zero (by positivity)) _
  have : NeZero (2 ^ n + m * n) := ⟨Nat.ne_of_gt hpos⟩
  rw [formulaDepth_eq_ecomplexity (sharedMuxCompose f n)]
  let embed (a : BitString (2 ^ n) × (Fin m → BitString n)) : BitString (2 ^ n + m * n) :=
    Fin.append a.1 (blocksEquiv.symm a.2)
  let decode (k : Fin (2 ^ n + m * n)) : Fin m × Fin n :=
    (finSumFinEquiv.symm k).elim (fun _ => (⟨0, hm⟩, ⟨0, hn⟩)) finProdFinEquiv.symm
  have heval (a : BitString (2 ^ n) × (Fin m → BitString n)) :
      sharedMuxCompose f n (embed a) = f (fun i => tableFn n a.1 (a.2 i)) := by
    simp only [embed, sharedMuxCompose_append, block_blocksEquiv_symm]
  refine ecomplexity_le_of_comap_map embed embed decode fun a _ b _ k hk => ?_
  rw [kwMuxCompose_iff]
  rintro ⟨hT, ha, hb⟩
  have hdiff : embed a k ≠ embed b k := hk ((heval a).trans ha) ((heval b).trans hb)
  obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
  rcases k' with k₁ | k₂
  · simp only [embed, finSumFinEquiv_apply_left, Fin.append_left] at hdiff
    exact absurd (congrFun hT k₁) hdiff
  · simp only [embed, finSumFinEquiv_apply_right, Fin.append_right, blocksEquiv_symm_apply] at hdiff
    simpa only [decode, Equiv.symm_apply_apply, Sum.elim_inr, differsAt_iff] using hdiff

/-- **Direct outer-function embedding for `KWMuxCompose f n`**: for every `n : ℕ` and
`f : BooleanFunction m`, `formulaDepth f ≤ CC(KWMuxCompose f n)` by fixing `T` to the first-bit
projection and repeating each outer bit across its `n`-bit block (at `n = 0`, no protocol can
output `Fin m × Fin 0`, so `CC(KWMuxCompose f 0) = ⊤`). -/
theorem formulaDepth_le_ecomplexity_kwMuxCompose {m n : ℕ}
    (f : BooleanFunction m) :
    (formulaDepth f : ℕ∞) ≤ Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Protocol.le_ecomplexity_iff.mpr fun p _ =>
      Fin.elim0 (p.run (fun _ => false, fun _ => Fin.elim0)
        (fun _ => false, fun _ => Fin.elim0)).2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [formulaDepth_eq_zero_of_arity_eq_zero rfl f]
    exact bot_le
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [formulaDepth_eq_ecomplexity f]
  let T : BitString (2 ^ n) := tableOfFn fun z : BitString n => z ⟨0, hn⟩
  refine ecomplexity_le_of_comap_map
    (fun u => (T, fun i _ => u i)) (fun v => (T, fun i _ => v i)) Prod.fst
    fun u hu v hv _ hres => ?_
  refine (kwMuxCompose_iff.mp (hres trivial trivial)) ⟨rfl, ?_, ?_⟩
  · simp only [T, tableFn_tableOfFn]
    exact hu
  · simp only [T, tableFn_tableOfFn]
    exact hv

/-- Extract an oriented sensitive edge `(u₀, v₀)` agreeing off `i` with `f u₀ = true` and
`f v₀ = false` from sensitivity of `f` at `(w, i)`. -/
theorem exists_sensitive_pair {m : ℕ} (f : BooleanFunction m) (w : BitString m)
    {i : Fin m} (hsens : f (Function.update w i (!w i)) ≠ f w) :
    ∃ u₀ v₀ : BitString m,
      f u₀ = true ∧ f v₀ = false ∧ ∀ j : Fin m, j ≠ i → u₀ j = v₀ j := by
  refine ⟨if f w then w else Function.update w i (!w i),
    if f w then Function.update w i (!w i) else w, ?_, ?_, ?_⟩
  · cases hfw : f w
    · simp only [hfw, Bool.false_eq_true, ↓reduceIte] at hsens ⊢
      exact Bool.eq_true_of_not_eq_false hsens
    · simp only [↓reduceIte, hfw]
  · cases hfw : f w
    · simp only [Bool.false_eq_true, ↓reduceIte, hfw]
    · simp only [hfw, ↓reduceIte] at hsens ⊢
      exact Bool.eq_false_of_not_eq_true hsens
  · intro j hj
    cases f w <;> simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hj]

/-- Given a sensitive edge `(u₀, v₀, i₀)` of `f` (agreeing off `i₀`, with `f u₀ = true` and
`f v₀ = false`), construct embeddings `embA, embB` of `MuxRel n` inputs into `KWMuxCompose f n`
inputs placing the inner input in block `i₀` and filling all other blocks identically for both
players from the shared truth table, forcing every valid `KWMuxCompose f n` answer to return block
`i₀` and a differing bit of the embedded inner inputs. -/
theorem exists_kwMuxCompose_sensitiveEdge_embed {m n : ℕ} {f : BooleanFunction m}
    {u₀ v₀ : BitString m} {i₀ : Fin m}
    (hu₀ : f u₀ = true) (hv₀ : f v₀ = false)
    (hagree : ∀ j : Fin m, j ≠ i₀ → u₀ j = v₀ j) :
    ∃ embA embB : BitString (2 ^ n) × BitString n → BitString (2 ^ n) × (Fin m → BitString n),
      ∀ a b out,
        a.1 = b.1 → tableFn n a.1 a.2 = true → tableFn n b.1 b.2 = false →
        KWMuxCompose f n (embA a) (embB b) out →
        out.1 = i₀ ∧ DiffersAt a.2 b.2 out.2 := by
  classical
  have hu₀_ne : u₀ i₀ ≠ v₀ i₀ := fun heq =>
    Bool.noConfusion (hu₀.symm.trans ((funext fun i =>
      if hi : i = i₀ then hi ▸ heq else hagree i hi) ▸ hv₀))
  let flipT : BitString (2 ^ n) → BitString (2 ^ n) :=
    if u₀ i₀ then id else fun T k => !T k
  have hflip_eval (T : BitString (2 ^ n)) (w : BitString n) :
      tableFn n (flipT T) w = if u₀ i₀ then tableFn n T w else !tableFn n T w := by
    cases h : u₀ i₀ <;> simp only [flipT, h, ↓reduceIte, id_eq, Bool.false_eq_true, tableFn]
  let pick (T : BitString (2 ^ n)) : Bool → BitString n :=
    Function.extend (tableFn n T) id (fun _ => fun _ => false)
  have hpick (T : BitString (2 ^ n)) (b : Bool) (hex : ∃ w : BitString n, tableFn n T w = b) :
      tableFn n T (pick T b) = b := by
    simpa only [pick, Function.extend_def, hex, ↓reduceDIte, id_eq] using hex.choose_spec
  let embedWith (u : BitString m) :
      BitString (2 ^ n) × BitString n → BitString (2 ^ n) × (Fin m → BitString n) :=
    fun p => (flipT p.1, fun i => if i = i₀ then p.2 else pick (flipT p.1) (u i))
  refine ⟨embedWith u₀, embedWith v₀, fun a b out hT ha hb hout => ?_⟩
  have hT' : flipT a.1 = flipT b.1 := congrArg flipT hT
  have hA_i0 : tableFn n (flipT a.1) a.2 = u₀ i₀ := by
    rw [hflip_eval, ha]
    cases u₀ i₀ <;> rfl
  have hB_i0 : tableFn n (flipT b.1) b.2 = v₀ i₀ := by
    rw [hflip_eval, hb]
    revert hu₀_ne
    cases u₀ i₀ <;> cases v₀ i₀ <;> decide
  have hex (c : Bool) : ∃ w : BitString n, tableFn n (flipT a.1) w = c := by
    by_cases hc : c = u₀ i₀
    · exact ⟨a.2, hc ▸ hA_i0⟩
    · have hcv : c = v₀ i₀ := by
        revert hc hu₀_ne
        cases c <;> cases u₀ i₀ <;> cases v₀ i₀ <;> decide
      exact ⟨b.2, hT' ▸ hcv ▸ hB_i0⟩
  have heval_embed (u : BitString m) (p : BitString (2 ^ n) × BitString n)
      (hp : tableFn n (flipT p.1) p.2 = u i₀)
      (hsurj : ∀ c : Bool, ∃ w : BitString n, tableFn n (flipT p.1) w = c) :
      (fun i => tableFn n (embedWith u p).1 ((embedWith u p).2 i)) = u :=
    funext fun i => by
      dsimp only [embedWith]
      split_ifs with hi
      · exact hi ▸ hp
      · exact hpick (flipT p.1) (u i) (hsurj (u i))
  have hres := kwMuxCompose_iff.mp hout
    ⟨hT', (heval_embed u₀ a hA_i0 hex).symm ▸ hu₀,
      (heval_embed v₀ b hB_i0 (fun c => hT' ▸ hex c)).symm ▸ hv₀⟩
  have hi0 : out.1 = i₀ := by
    by_contra hne
    have hsame : (embedWith u₀ a).2 out.1 = (embedWith v₀ b).2 out.1 := by
      simp only [embedWith, hne, ↓reduceIte, hT', hagree out.1 hne]
    exact (differsAt_iff.mp hres) (congrFun hsame out.2)
  exact ⟨hi0, by simpa only [embedWith, hi0, ↓reduceIte] using hres⟩

/-- **Inner multiplexor embedding for `KWMuxCompose f n`**: for every surjective
`f : BooleanFunction m` and every `n : ℕ`, `CC(MuxRel n) ≤ CC(KWMuxCompose f n)` via a sensitive
edge `(u₀, v₀, i₀)` of `f`, placing the `MuxRel n` inputs in block `i₀` and filling all blocks
`i ≠ i₀` identically for both players from the shared truth table. -/
theorem ecomplexity_muxRel_le_ecomplexity_kwMuxCompose_of_surjective {m n : ℕ}
    {f : BooleanFunction m} (hf : Function.Surjective f) :
    Protocol.ecomplexity (MuxRel n) Set.univ Set.univ ≤
      Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ := by
  obtain ⟨a, i₀, hsens⟩ := BooleanFunction.exists_sensitive_coord_of_surjective hf
  have hflip : f (Function.update a i₀ (!a i₀)) ≠ f a := by
    cases ha : a i₀
    · rw [Bool.not_false]
      have hupd : Function.update a i₀ false = a := by
        rw [← ha, Function.update_eq_self]
      rwa [hupd] at hsens
    · rw [Bool.not_true]
      have hupd : Function.update a i₀ true = a := by
        rw [← ha, Function.update_eq_self]
      rw [hupd] at hsens
      exact hsens.symm
  obtain ⟨u₀, v₀, hu₀, hv₀, hagree⟩ := exists_sensitive_pair f a hflip
  obtain ⟨embA, embB, hspec⟩ := exists_kwMuxCompose_sensitiveEdge_embed (n := n) hu₀ hv₀ hagree
  exact ecomplexity_le_of_comap_map embA embB Prod.snd fun x _ y _ out hout =>
    muxRel_iff.mpr fun ⟨hT, hx, hy⟩ => (hspec x y out hT hx hy (hout trivial trivial)).2

/-- **Weak multiplexor KRW composition conjecture** [Meir2020]: there exist `ε > 0` and `c : ℝ`
such that for all surjective `f : BooleanFunction m` (`1 ≤ m`) and `1 ≤ n`,
`formulaDepth f + ε * n ≤ CC(KW_f ⋄_{KRW} MuxRel n) + c`.
This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakMuxKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {m n : ℕ} (f : BooleanFunction m),
    1 ≤ m → 1 ≤ n → Function.Surjective f →
    (formulaDepth f : ℝ) + ε * (n : ℝ) ≤
      ((Protocol.ecomplexity (KWMuxCompose f n) Set.univ Set.univ).toNat : ℝ) + c

/-- Input arity of `k`-fold iterated shared-table multiplexor composition at block width `m`. -/
@[expose] def muxIterArity (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ m + muxIterArity m k * m

@[simp] theorem muxIterArity_zero (m : ℕ) : muxIterArity m 0 = 1 := rfl

@[simp] theorem muxIterArity_succ (m k : ℕ) :
    muxIterArity m (k + 1) = 2 ^ m + muxIterArity m k * m := rfl

private theorem one_le_muxIterArity (m k : ℕ) : 1 ≤ muxIterArity m k := by
  induction k with
  | zero => exact le_rfl
  | succ k _ =>
    rw [muxIterArity_succ]
    have := Nat.one_le_two_pow (n := m)
    omega

/-- `k`-fold iterated shared-table multiplexor composition `muxIterFn m k`. -/
@[expose] def muxIterFn (m : ℕ) : (k : ℕ) → BooleanFunction (muxIterArity m k)
  | 0 => fun x => x ⟨0, Nat.zero_lt_one⟩
  | k + 1 => sharedMuxCompose (muxIterFn m k) m

private theorem muxIterArity_le {m : ℕ} (hm : 2 ≤ m) :
    ∀ k : ℕ, muxIterArity m k ≤ 2 * m ^ k * 2 ^ m := by
  have haux : ∀ k ≥ 1, muxIterArity m k + 2 ^ m ≤ 2 * m ^ k * 2 ^ m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [muxIterArity_succ, muxIterArity_zero, one_mul, pow_one]
      have h2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      have h3 : 3 ≤ 2 * m := by omega
      nlinarith
    | succ k hk ih =>
      rw [muxIterArity_succ, pow_succ]
      have hstep : 2 ^ m + muxIterArity m k * m + 2 ^ m ≤ (muxIterArity m k + 2 ^ m) * m := by
        nlinarith [Nat.one_le_two_pow (n := m)]
      calc 2 ^ m + muxIterArity m k * m + 2 ^ m
          ≤ (muxIterArity m k + 2 ^ m) * m := hstep
        _ ≤ (2 * m ^ k * 2 ^ m) * m := Nat.mul_le_mul_right m ih
        _ = 2 * (m ^ k * m) * 2 ^ m := by ring
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [muxIterArity_zero, pow_zero, mul_one]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  · exact (Nat.le_add_right _ _).trans (haux k hk)

/-- Block arity `m(n) = ⌊log₂ n⌋ / 2` for `muxIterLang`. -/
@[expose] def muxIterBlockSize (n : ℕ) : ℕ := Nat.log 2 n / 2

/-- Iteration depth `k(n) = ⌊m(n) / (2 * (⌈log₂ m(n)⌉ + 1))⌋` for `muxIterLang`. -/
@[expose] def muxIterDepthParam (n : ℕ) : ℕ :=
  muxIterBlockSize n / (2 * (Nat.clog 2 (muxIterBlockSize n) + 1))

/-- Arity fit bound for `muxIterLang`: `muxIterArity (m n) (k n) ≤ n` for all `n ≥ 16`. -/
theorem muxIterArity_le_input {n : ℕ} (hn : 16 ≤ n) :
    muxIterArity (muxIterBlockSize n) (muxIterDepthParam n) ≤ n := by
  set m := muxIterBlockSize n
  set k := muxIterDepthParam n
  have hlog4 : 4 ≤ Nat.log 2 n := by
    have : 2 ^ 4 ≤ n := by omega
    exact Nat.le_log_of_pow_le one_lt_two this
  have hm2 : 2 ≤ m := by
    change 2 ≤ Nat.log 2 n / 2
    omega
  have hmk_le : 2 * m ^ k ≤ 2 ^ m := by
    have hm_pow : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
    have hmul : 2 * (Nat.clog 2 m * k) ≤ m := by
      have h1 : (2 * (Nat.clog 2 m + 1)) * k ≤ m := Nat.mul_div_le m _
      nlinarith
    have hpow1 : m ^ k ≤ 2 ^ (Nat.clog 2 m * k) := by
      calc m ^ k ≤ (2 ^ Nat.clog 2 m) ^ k := Nat.pow_le_pow_left hm_pow k
        _ = 2 ^ (Nat.clog 2 m * k) := (pow_mul 2 _ _).symm
    have hexp : 1 + Nat.clog 2 m * k ≤ m := by omega
    calc 2 * m ^ k ≤ 2 * 2 ^ (Nat.clog 2 m * k) := Nat.mul_le_mul_left 2 hpow1
      _ = 2 ^ (1 + Nat.clog 2 m * k) := by rw [pow_add, pow_one]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hexp
  have h2m_le : 2 ^ (2 * m) ≤ n := two_pow_mul_log_div_le 2 (by omega)
  calc muxIterArity m k ≤ 2 * m ^ k * 2 ^ m := muxIterArity_le hm2 k
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hmk_le
    _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
    _ ≤ n := h2m_le

/-- Slice `n` of the explicit iterated shared-table multiplexor language `muxIterLang`. -/
@[expose] def muxIterSlice (n : ℕ) : BooleanFunction n :=
  if hn : 16 ≤ n then
    let m := muxIterBlockSize n
    let k := muxIterDepthParam n
    have hb : muxIterArity m k ≤ n := muxIterArity_le_input hn
    fun w => muxIterFn m k fun i => w ⟨i.val, by omega⟩
  else
    fun _ => false

/-- Explicit polynomial-time iterated shared-table multiplexor language
`Language.ofSlices muxIterSlice` [Meir2020]. -/
@[expose] def muxIterLang : Language Bool :=
  Language.ofSlices muxIterSlice

/-- One bottom-up shared-table multiplexor evaluation step on raw bit lists. -/
private def muxIterListStep (m twoPowM : ℕ) (cur : List Bool) : List Bool :=
  let tbl := cur.take twoPowM
  let body := cur.drop twoPowM
  (listRows (body.length / m) m body).map fun row =>
    (tbl[boundedBinaryValue tbl.length row]?).getD false

private theorem length_muxIterListStep_le (m twoPowM : ℕ) (cur : List Bool) :
    (muxIterListStep m twoPowM cur).length ≤ cur.length := by
  simp only [muxIterListStep, List.length_map, length_listRows, List.length_drop]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

private theorem length_iterate_muxIterListStep_le (m twoPowM : ℕ) (cur : List Bool) :
    ∀ i : ℕ, ((muxIterListStep m twoPowM)^[i] cur).length ≤ cur.length
  | 0 => le_rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact (length_muxIterListStep_le m twoPowM _).trans
        (length_iterate_muxIterListStep_le m twoPowM cur i)

private theorem muxIterListStep_ofFn {m j : ℕ} (hm : 0 < m)
    (x : BitString (muxIterArity m (j + 1))) :
    muxIterListStep m (2 ^ m) (List.ofFn x) =
      List.ofFn fun i : Fin (muxIterArity m j) =>
        tableFn m (fstBits (a := 2 ^ m) (b := muxIterArity m j * m) x)
          (BitString.block (sndBits (a := 2 ^ m) (b := muxIterArity m j * m) x) i) := by
  let T : BitString (2 ^ m) := fstBits (a := 2 ^ m) (b := muxIterArity m j * m) x
  let X : BitString (muxIterArity m j * m) := sndBits (a := 2 ^ m) (b := muxIterArity m j * m) x
  have htake : (List.ofFn x).take (2 ^ m) = List.ofFn T := by
    have h := drop_take_ofFn x (off := 0) (len := 2 ^ m)
      (by
        rw [muxIterArity_succ]
        omega)
    simp only [List.drop_zero, zero_add] at h
    exact h
  have hdrop : (List.ofFn x).drop (2 ^ m) = List.ofFn X := by
    have h := drop_take_ofFn x (off := 2 ^ m) (len := muxIterArity m j * m)
      (by rw [muxIterArity_succ])
    have hlen : ((List.ofFn x).drop (2 ^ m)).length ≤ muxIterArity m j * m := by
      rw [List.length_drop, List.length_ofFn, muxIterArity_succ]
      omega
    rw [List.take_of_length_le hlen] at h
    exact h
  dsimp only [muxIterListStep]
  rw [htake, hdrop]
  have hdiv : (List.ofFn X).length / m = muxIterArity m j := by
    rw [List.length_ofFn, Nat.mul_div_cancel _ hm]
  rw [hdiv, listRows_ofFn (k := muxIterArity m j) (m := m) X, List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  have hlt' : binaryValue (List.ofFn (BitString.block X i)) < (List.ofFn T).length := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn (BitString.block X i))
  simp only [Function.comp_def, tableFn, boundedBinaryValue_eq, Nat.min_eq_right hlt'.le,
    List.getElem?_eq_getElem hlt', Option.getD_some, List.getElem_ofFn, T, X]

private theorem iterate_muxIterListStep_ofFn {m : ℕ} (hm : 0 < m) :
    ∀ (k : ℕ) (x : BitString (muxIterArity m k)),
      (muxIterListStep m (2 ^ m))^[k] (List.ofFn x) = [muxIterFn m k x]
  | 0, x => by
      simp only [Function.iterate_zero, id_eq, muxIterFn]
      refine List.ext_getElem ?_ fun i hi _ => ?_
      · exact (List.length_ofFn).trans (muxIterArity_zero m)
      · have hi0 : i = 0 := by
          rw [List.length_ofFn, muxIterArity_zero] at hi
          omega
        subst hi0
        rfl
  | k + 1, x => by
      rw [Function.iterate_succ_apply, muxIterListStep_ofFn hm x]
      exact iterate_muxIterListStep_ofFn hm k _

private theorem muxIterSlice_ofList (w : List Bool) :
    muxIterSlice w.length (ofList w.length w) =
      let m := muxIterBlockSize w.length
      let k := muxIterDepthParam w.length
      if 16 ≤ w.length then
        (((muxIterListStep m (2 ^ m))^[k] (w.take (muxIterArity m k)))[0]?).getD false
      else false := by
  dsimp only
  by_cases hn : 16 ≤ w.length
  · simp only [muxIterSlice, hn, ↓reduceDIte, ↓reduceIte]
    set m := muxIterBlockSize w.length
    set k := muxIterDepthParam w.length
    have hb : muxIterArity m k ≤ w.length := muxIterArity_le_input hn
    have hmpos : 0 < m := by
      have hlog4 : 4 ≤ Nat.log 2 w.length := Nat.le_log_of_pow_le one_lt_two (by omega)
      change 0 < Nat.log 2 w.length / 2
      omega
    have hx := drop_take_ofList_eq_ofFn w (off := 0) (len := muxIterArity m k) (by omega)
    simp only [List.drop_zero, zero_add] at hx
    rw [hx, iterate_muxIterListStep_ofFn hmpos k]
    rfl
  · simp only [muxIterSlice, hn, ↓reduceDIte, ↓reduceIte]

/-- Parameters for the bounded arity recurrence in `muxIterLang_mem_P`: block size `m`, table
length `2 ^ m`, and input-length cap. -/
structure MuxArityPar where
  /-- Block width `m`. -/
  blockSize : ℕ
  /-- Truth-table length `2 ^ m`. -/
  tableSize : ℕ
  /-- Input-length cap `w.length + 1`. -/
  cap : ℕ

/-- Unary triple encoding of `MuxArityPar` as `(blockSize, (tableSize, cap))`. -/
public enc_structure encMuxArityPar : MuxArityPar where
  blockSize : encUnary,
  tableSize : encUnary,
  cap : encUnary

/-- Input to one `muxIterListStep`: block size `m`, table length `2 ^ m`, and current bit list. -/
structure MuxStepIn where
  /-- Block width `m`. -/
  blockSize : ℕ
  /-- Truth-table length `2 ^ m`. -/
  tableSize : ℕ
  /-- Current raw bit list. -/
  bits : List Bool

/-- Framing encoding of `MuxStepIn` as `(blockSize, (tableSize, bits))`. -/
public enc_structure encMuxStepIn : MuxStepIn where
  blockSize : encUnary,
  tableSize : encUnary,
  bits : encBits

private theorem iterate_arStep_eq_muxIterArity (w : List Bool) (hn : 16 ≤ w.length) :
    ((fun (p : MuxArityPar) (acc : ℕ) => min p.cap (p.tableSize + acc * p.blockSize))
      ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length, w.length + 1⟩)^[
        muxIterDepthParam w.length] 1 =
      muxIterArity (muxIterBlockSize w.length) (muxIterDepthParam w.length) := by
  have hb := muxIterArity_le_input hn
  have hlog4 : 4 ≤ Nat.log 2 w.length := Nat.le_log_of_pow_le one_lt_two (by omega)
  have hm1 : 1 ≤ muxIterBlockSize w.length := by
    change 1 ≤ Nat.log 2 w.length / 2
    omega
  have hmono : ∀ j ≤ muxIterDepthParam w.length,
      muxIterArity (muxIterBlockSize w.length) j ≤ w.length + 1 := fun j hj => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    have hle_k : muxIterArity (muxIterBlockSize w.length) j ≤
        muxIterArity (muxIterBlockSize w.length) (j + d) := by
      clear hd hj
      induction d with
      | zero => exact le_rfl
      | succ d ih =>
        rw [← Nat.add_assoc, muxIterArity_succ]
        exact ih.trans ((Nat.le_mul_of_pos_right _ hm1).trans (Nat.le_add_left _ _))
    rw [← hd] at hle_k
    omega
  have hind : ∀ j ≤ muxIterDepthParam w.length,
      ((fun (p : MuxArityPar) (acc : ℕ) => min p.cap (p.tableSize + acc * p.blockSize))
        ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length, w.length + 1⟩)^[j] 1 =
        muxIterArity (muxIterBlockSize w.length) j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      dsimp only
      rw [← muxIterArity_succ, Nat.min_eq_right (hmono (j + 1) hj)]
  exact hind _ le_rfl

private theorem computableInPolyTime_muxIterListStep :
    ComputableInPolyTime (fun p : MuxStepIn => muxIterListStep p.blockSize p.tableSize p.bits)
      encMuxStepIn encBits := by
  have hrows : ComputableInPolyTime
      (fun p : MuxStepIn =>
        BitString.listRows ((p.bits.drop p.tableSize).length / p.blockSize) p.blockSize
          (p.bits.drop p.tableSize))
      encMuxStepIn (encList encBits) :=
    ComputableInPolyTime.bitsCompleteRowsWithInput (by polytime) (by polytime)
  have hlookup : ComputableInPolyTime
      (fun q : MuxStepIn × List Bool =>
        ((q.1.bits.take q.1.tableSize)[boundedBinaryValue (q.1.bits.take q.1.tableSize).length
          q.2]?).getD false)
      (encProd encMuxStepIn encBits) encBool := by
    have hidx : ComputableInPolyTime
        (fun q : MuxStepIn × List Bool =>
          boundedBinaryValue (q.1.bits.take q.1.tableSize).length q.2)
        (encProd encMuxStepIn encBits) encUnary :=
      ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by polytime) (by polytime)
    polytime
  exact ComputableInPolyTime.mapToBitsWithInput hrows hlookup

/-- **Machine-checked polynomial-time uniformity (`muxIterLang ∈ P encBits`)**: `muxIterLang` is
decided in polynomial time on canonical multi-tape Turing machines. -/
theorem muxIterLang_mem_P : (muxIterLang : Set (List Bool)) ∈ P encBits := by
  have hm : ComputableInPolyTime (fun w : List Bool => muxIterBlockSize w.length)
      encBits encUnary := polyTime_log_div 2
  have hk : ComputableInPolyTime (fun w : List Bool => muxIterDepthParam w.length)
      encBits encUnary := by
    polytime [muxIterDepthParam]
  have htwoPow : ComputableInPolyTime
      (fun w : List Bool => 2 ^ muxIterBlockSize w.length) encBits encUnary :=
    polyTime_two_pow_log_div 2
  have hcap : ComputableInPolyTime (fun w : List Bool => w.length + 1) encBits encUnary := by
    polytime
  let arStep (p : MuxArityPar) (acc : ℕ) : ℕ := min p.cap (p.tableSize + acc * p.blockSize)
  have hpar : ComputableInPolyTime
      (fun w : List Bool => (muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length))
      encBits (encProd encUnary encUnary) := by
    polytime
  have harStep : ComputableInPolyTime (fun q : MuxArityPar × ℕ => arStep q.1 q.2)
      (encProd encMuxArityPar encUnary) encUnary := by
    polytime [arStep]
  have harCap : ComputableInPolyTime
      (fun w : List Bool =>
        (arStep ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length, w.length + 1⟩)^[
          muxIterDepthParam w.length] 1)
      encBits encUnary :=
    ComputableInPolyTime.iterateWith (step := arStep) (by polytime)
      hk (by polytime) harStep (bound := fun w => w.length + 1)
      (by simpa only [encUnary_apply, List.length_replicate] using hcap.polyBounded)
      fun w i _ => by
        simp only [encUnary_apply, List.length_replicate]
        cases i with
        | zero =>
          simp only [Function.iterate_zero, id_eq]
          omega
        | succ _ =>
          rw [Function.iterate_succ_apply']
          exact Nat.min_le_left _ _
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => muxIterListStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
    have hmk : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List Bool => MuxStepIn.mk p.1.1 p.1.2 p.2)
        (encProd (encProd encUnary encUnary) encBits) encMuxStepIn := by
      polytime
    exact computableInPolyTime_muxIterListStep.comp hmk
  exact ofSlices_mem_P_of_iteratedHead muxIterSlice 16 (encProd encUnary encUnary) encBits
    (fun w => (muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length))
    (fun w => muxIterDepthParam w.length)
    (fun w => w.take ((arStep ⟨muxIterBlockSize w.length, 2 ^ muxIterBlockSize w.length,
      w.length + 1⟩)^[muxIterDepthParam w.length] 1))
    (fun p => muxIterListStep p.1 p.2) id hpar hk
    (by polytime) hstep (by polytime)
    (fun w => w.length)
    (by simpa only [encUnary_apply, List.length_replicate] using
      ComputableInPolyTime.length_bits.polyBounded)
    (fun w i _ => by
      simpa only [encBits_apply] using (length_iterate_muxIterListStep_le _ _ _ i).trans
        ((List.length_take).trans_le (Nat.min_le_right _ _)))
    (fun w => by
      rw [muxIterSlice_ofList]
      by_cases hn : 16 ≤ w.length <;> simp [hn, arStep, iterate_arStep_eq_muxIterArity])

/-- Unconditional restriction lower bound:
`formulaDepth (muxIterFn m k) ≤ formulaDepth (muxIterSlice n)`. -/
private theorem formulaDepth_muxIterFn_le_muxIterSlice {n : ℕ} (hn : 16 ≤ n) :
    formulaDepth (muxIterFn (muxIterBlockSize n) (muxIterDepthParam n)) ≤
      formulaDepth (muxIterSlice n) := by
  set m := muxIterBlockSize n
  set k := muxIterDepthParam n
  have hb : muxIterArity m k ≤ n := muxIterArity_le_input hn
  refine formulaDepth_le_of_literal_sub
    (fun i : Fin n => if h1 : i.val < muxIterArity m k then
      Cslib.Circuits.Formula.input ⟨i.val, h1⟩ else Cslib.Circuits.Formula.const false)
    (fun i => by
      split_ifs <;>
        simp only [Cslib.Circuits.Formula.depthWith_input, Cslib.Circuits.Formula.depthWith_const,
          binaryCost_const])
    fun x => ?_
  simp only [muxIterSlice, hn, ↓reduceDIte]
  congr 1
  funext i
  have hi : i.val < muxIterArity m k := i.isLt
  simp only [hi, ↓reduceDIte, Cslib.Circuits.Formula.eval_input]
  rfl

private theorem surjective_sharedMuxCompose' {m n : ℕ} (hn : 1 ≤ n) {f : BooleanFunction m}
    (hf : Function.Surjective f) : Function.Surjective (sharedMuxCompose f n) := by
  intro b
  obtain ⟨u, hu⟩ := hf b
  let g : BooleanFunction n := fun x => x ⟨0, hn⟩
  let T : BitString (2 ^ n) := tableOfFn g
  let X : BitString (m * n) := blocksEquiv.symm fun i _ => u i
  refine ⟨Fin.append T X, ?_⟩
  rw [sharedMuxCompose_append]
  have harg : (fun i : Fin m => tableFn n T (BitString.block X i)) = u := funext fun i => by
    dsimp only [T]
    rw [tableFn_tableOfFn]
    dsimp only [g, X]
    rw [congrFun (block_blocksEquiv_symm (fun i _ => u i)) i]
  rw [harg, hu]

private theorem surjective_muxIterFn {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, Function.Surjective (muxIterFn m k)
  | 0 => fun b => ⟨fun _ => b, rfl⟩
  | k + 1 => surjective_sharedMuxCompose' hm (surjective_muxIterFn hm k)

private theorem muxIterFn_depth_ge_of_weakMux {m : ℕ} (hm : 1 ≤ m) {ε c : ℝ}
    (hstep : ∀ {m' n' : ℕ} (f' : BooleanFunction m'),
      1 ≤ m' → 1 ≤ n' → Function.Surjective f' →
      (formulaDepth f' : ℝ) + ε * (n' : ℝ) ≤
        ((Protocol.ecomplexity (KWMuxCompose f' n') Set.univ Set.univ).toNat : ℝ) + c) :
    ∀ k : ℕ, (k : ℝ) * (ε * (m : ℝ) - c) ≤ (formulaDepth (muxIterFn m k) : ℝ)
  | 0 => by
      simp only [Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
  | k + 1 => by
      have ih := muxIterFn_depth_ge_of_weakMux hm hstep k
      have h1 := hstep (muxIterFn m k) (one_le_muxIterArity m k) hm (surjective_muxIterFn hm k)
      have hle_e := ecomplexity_kwMuxCompose_le_formulaDepth_sharedMuxCompose
        (one_le_muxIterArity m k) hm (muxIterFn m k)
      have hne : Protocol.ecomplexity (KWMuxCompose (muxIterFn m k) m) Set.univ Set.univ ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_e
      rw [← ENat.natCast_toNat hne] at hle_e
      have h2 : (Protocol.ecomplexity (KWMuxCompose (muxIterFn m k) m) Set.univ Set.univ).toNat ≤
          formulaDepth (muxIterFn m (k + 1)) := Nat.cast_le.mp hle_e
      cast_linarith

/-- **Meir (CC 2020) Multiplexor Completeness (`WeakMuxKRWConjecture → muxIterLang ∉ NC¹`):**
assuming `WeakMuxKRWConjecture`, `muxIterLang` does not belong to non-uniform `NC 1` [Meir2020]. -/
theorem muxIterLang_notMem_NC_one_of_weakMuxKRW (hmux : WeakMuxKRWConjecture) :
    muxIterLang ∉ NC 1 := by
  obtain ⟨ε, hε, c, hstep⟩ := hmux
  refine notMem_NC_one_of_depth_amplification muxIterLang (β := 8) (c := c) hε fun M => ?_
  set t := max 6 (2 * M + 6)
  set n := 2 ^ (2 ^ (t + 1))
  have hn16 : 16 ≤ n := by
    have h4 : 4 ≤ 2 ^ (t + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
    exact (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos h4)
  have hlogn : Nat.log 2 n = 2 ^ (t + 1) := Nat.log_pow one_lt_two _
  have hm_eq : muxIterBlockSize n = 2 ^ t := by
    rw [muxIterBlockSize, hlogn, pow_succ, Nat.mul_div_cancel _ two_pos]
  have hk_eq : muxIterDepthParam n = 2 ^ t / (2 * (t + 1)) := by
    rw [muxIterDepthParam, hm_eq, Nat.clog_pow 2 t one_lt_two]
  have hk_gt : M < muxIterDepthParam n := by
    rw [hk_eq]
    have hsq := Nat.sq_le_two_pow (by omega : 4 ≤ t)
    have ht_ge : 2 * M + 6 ≤ t := le_max_right 6 (2 * M + 6)
    have hmul : (M + 1) * (2 * (t + 1)) ≤ 2 ^ t := by nlinarith
    have hdiv : M + 1 ≤ 2 ^ t / (2 * (t + 1)) := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega
  have h2t_gt : M < 2 ^ t := lt_of_lt_of_le (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨n, muxIterDepthParam n, (2 ^ t : ℝ), by exact_mod_cast h2t_gt,
    by exact_mod_cast hk_gt, ?_, ?_⟩
  · rw [hlogn, pow_succ]
    have h2le : 2 ≤ 2 ^ t := Nat.le_self_pow (by omega) 2
    cast_linarith
  · have hm_pos : 1 ≤ muxIterBlockSize n := by
      rw [hm_eq]
      exact Nat.one_le_two_pow
    have hiter := muxIterFn_depth_ge_of_weakMux (m := muxIterBlockSize n) hm_pos hstep
      (muxIterDepthParam n)
    have hrest : (formulaDepth (muxIterFn (muxIterBlockSize n) (muxIterDepthParam n)) : ℝ) ≤
        (formulaDepth (muxIterLang.slice n) : ℝ) := by
      simpa only [muxIterLang, Language.slice_ofSlices] using
        (Nat.cast_le (α := ℝ)).mpr (formulaDepth_muxIterFn_le_muxIterSlice hn16)
    rw [hm_eq] at hiter hrest
    have hiter' : (muxIterDepthParam n : ℝ) * (ε * (2 ^ t : ℝ) - c) ≤
        (formulaDepth (muxIterFn (2 ^ t) (muxIterDepthParam n)) : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hiter
    exact hiter'.trans hrest

/-- **Meir (CC 2020) Completeness Theorem (`WeakMuxKRWConjecture → P ⊄ NC¹`):**
assuming `WeakMuxKRWConjecture`, `muxIterLang ∈ P encBits` lies outside non-uniform `NC 1`
[Meir2020]. -/
theorem exists_mem_P_notMem_NC_one_of_weakMuxKRW (hmux : WeakMuxKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨muxIterLang, muxIterLang_mem_P, muxIterLang_notMem_NC_one_of_weakMuxKRW hmux⟩

end Multiplexor

end Cslib.Communication
