/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.CatastrophicCycle
public import CslibFrontier.Foundations.Data.Code.TrellisStream
import CslibFrontier.Foundations.LinearAlgebra.SubmoduleFinrank

/-!
# Free distance and block codes of a linear state machine

The sequences that a linear state machine generates from zero are closed under addition, so their
free distance is the least weight of a nonzero sequence. The label words of the paths of a fixed
length from zero to a subspace of states form a linear block code. If the machine is lossless, the
cycles at zero give a code of dimension at least `(l - m) k`, where `m` is the number of state
coordinates. So the free distance is at most the largest minimum distance of a linear code with
these parameters.

## Main definitions

* `Cslib.Code.LinearStateMachine.pathCode`: the linear block code.

## Main results

* `Cslib.Code.LinearStateMachine.freeDist_eq_iInf_streamWeight`: free distance as a weight.
* `Cslib.Code.LinearStateMachine.coe_pathCode`: the code is the block code of the tagged encoder.
* `Cslib.Code.LinearStateMachine.le_finrank_pathCode`: the dimension bound.
* `Cslib.Code.LinearStateMachine.exists_freeDist_le_minDist`: the bound on free distance.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 14.12, p. 506, and Problem 14.23,
  p. 512][Roth2006]
-/

public section

namespace Cslib.Code

open Finset

namespace LinearStateMachine

/-- The weight of a stream is the supremum of the weights of its prefixes. -/
theorem streamWeight_eq_iSup {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (w : ℕ → Fin n → F) :
    streamWeight w = ⨆ l : ℕ, ((∑ i ∈ range l, hammingNorm (w i) : ℕ) : ℕ∞) := by
  let S (l : ℕ) : Finset (ℕ × Fin n) := (range l ×ˢ univ).filter fun p => w p.1 p.2 ≠ 0
  have hS (l : ℕ) : ∑ i ∈ range l, hammingNorm (w i) = (S l).card := by
    simp only [S, card_filter, sum_product, hammingNorm]
  simp only [hS, ← Set.encard_coe_eq_coe_finsetCard]
  refine le_antisymm ?_ (iSup_le fun l => Set.encard_le_encard fun p hp => ?_)
  · refine ENat.forall_natCast_le_iff_le.mp fun c hc => ?_
    obtain ⟨t, ht, htc⟩ := Set.exists_subset_encard_eq hc
    have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
    obtain ⟨l, hl⟩ := (hfin.image Prod.fst).bddAbove
    refine le_iSup_of_le (l + 1) (htc ▸ Set.encard_le_encard fun p hp => ?_)
    have h₁ : p.1 ≤ l := hl ⟨p, hp, rfl⟩
    have h₂ : w p.1 p.2 ≠ 0 := ht hp
    simpa [S, h₂] using h₁
  · exact (mem_filter.mp hp).2

variable {F : Type*} {k n m : ℕ}

/-- The label stream of the tagged encoder is the output sequence of the machine. -/
theorem encodeStream_eq_output [Semiring F] (G : LinearStateMachine F k n m) (s : Fin m → F)
    (u : ℕ → Fin k → F) : G.encoder.encodeStream s u = G.output s u := by
  have h (i : ℕ) : G.encoder.mtr s (Stream'.take i u) = G.state s u i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine (congrArg (G.encoder.mtr s) (Stream'.take_succ' ..)).trans ?_
      rw [Cslib.FLTS.mtr, List.foldl_append]
      exact congrArg (fun x => G.nextState x (u i)) ih
  funext i
  exact congrArg (fun x => G.label x (u i)) (h i)

/-- The free distance of the sequences generated from zero is the least weight of a nonzero one.
This is the observation before [Roth2006], Example 14.11, p. 479. -/
theorem freeDist_eq_iInf_streamWeight [Ring F] [DecidableEq F] (G : LinearStateMachine F k n m) :
    G.encoder.freeDist 0 = ⨅ u, ⨅ _ : G.output 0 u ≠ 0, streamWeight (G.output 0 u) := by
  have key (u v : ℕ → Fin k → F) :
      (⨆ l : ℕ, ((∑ i ∈ range l, hammingDist (G.output 0 u i) (G.output 0 v i) : ℕ) : ℕ∞)) =
        streamWeight (G.output 0 (v - u)) := by
    rw [streamWeight_eq_iSup]
    refine iSup_congr fun l => congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [hammingDist_eq_hammingNorm, ← sub_self (0 : Fin m → F), output_sub, neg_add_eq_sub]
    simp
  have hne (u v : ℕ → Fin k → F) : G.output 0 (v - u) ≠ 0 ↔ G.output 0 u ≠ G.output 0 v := by
    have : G.output 0 (v - u) = G.output 0 v - G.output 0 u := by
      funext t
      simpa using G.output_sub 0 0 v u t
    rw [this, sub_ne_zero, ne_comm]
  have e : G.encoder.freeDist 0 = ⨅ u : ℕ → Fin k → F, ⨅ v : ℕ → Fin k → F,
      ⨅ _ : G.output 0 u ≠ G.output 0 v,
        ⨆ l : ℕ, ((∑ i ∈ range l, hammingDist (G.output 0 u i) (G.output 0 v i) : ℕ) : ℕ∞) := by
    have h : G.encoder.encodeStream 0 = G.output 0 := funext (encodeStream_eq_output G 0)
    rw [Trellis.Encoder.freeDist, h]
    rfl
  rw [e]
  refine le_antisymm (le_iInf₂ fun u hu => ?_) (le_iInf fun u => le_iInf₂ fun v h => ?_)
  · refine iInf_le_of_le 0 (iInf₂_le_of_le u ((hne 0 u).mp (by rwa [sub_zero])) ?_)
    exact (key 0 u).le.trans_eq (by rw [sub_zero])
  · exact (iInf₂_le (v - u) ((hne u v).mpr h)).trans_eq (key u v).symm

section

variable [CommRing F] (G : LinearStateMachine F k n m)

private theorem state_smul (c : F) (u : ℕ → Fin k → F) (t : ℕ) :
    G.state 0 (c • u) t = c • G.state 0 u t := by
  induction t with
  | zero => simp [state]
  | succ t ih => simp [state, nextState, ih, Matrix.smul_vecMul]

/-- The end state and the labels of the path from zero with the first `l` tags of a stream. -/
private def pathMap (l : ℕ) :
    (ℕ → Fin k → F) →ₗ[F] (Fin m → F) × (Fin l → Fin n → F) where
  toFun u := (G.state 0 u l, fun i => G.output 0 u i)
  map_add' u v := Prod.ext (by simpa using G.state_add 0 0 u v l)
    (funext fun i => by simpa using G.output_add 0 0 u v i)
  map_smul' c u := Prod.ext (G.state_smul c u l)
    (funext fun i => by simp [output, label, state_smul, Matrix.smul_vecMul])

/-- The words that label the paths of length `l` from zero to a state in `T`. With `T = ⊤` this is
the code `C_l(G)` of [Roth2006], §14.1.3, and with `T = ⊥` it is the code of the cycles at zero. -/
def pathCode (T : Submodule F (Fin m → F)) (l : ℕ) : Submodule F (Fin l → Fin n → F) :=
  ((T.comap (LinearMap.fst F _ _)).comap (G.pathMap l)).map
    (LinearMap.snd F (Fin m → F) _ ∘ₗ G.pathMap l)

theorem mem_pathCode {T : Submodule F (Fin m → F)} {l : ℕ} {w : Fin l → Fin n → F} :
    w ∈ G.pathCode T l ↔
      ∃ u : ℕ → Fin k → F, G.state 0 u l ∈ T ∧ (fun i : Fin l => G.output 0 u i) = w :=
  Iff.rfl

/-- [Roth2006], Problem 14.12, part 1, p. 506. The block codes of a linear state machine are linear
spaces. This does not need losslessness. -/
theorem coe_pathCode (T : Submodule F (Fin m → F)) (l : ℕ) :
    (G.pathCode T l : Set (Fin l → Fin n → F)) = G.encoder.blockCode 0 T l := by
  have henc (u : ℕ → Fin k → F) (x : List.Vector (Fin k → F) l)
      (hx : x.toList = List.ofFn fun i : Fin l => u i) :
      G.encoder.encodeBlock 0 x = fun i : Fin l => G.output 0 u i := by
    funext i
    have := (G.encoder_prefix 0 u l).2
    have e : G.encoder.encode 0 x.toList = List.ofFn fun i : Fin l => G.output 0 u i :=
      (congrArg _ hx).trans this
    change (G.encoder.encode 0 x.toList).get _ = _
    simp only [List.get_eq_getElem, e, List.getElem_ofFn]
    rfl
  ext w
  rw [SetLike.mem_coe, mem_pathCode]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨List.ofFn fun i : Fin l => u i, List.length_ofFn⟩, ?_, henc u _ rfl⟩
    exact ((G.encoder_prefix 0 u l).1 ▸ hu : _ ∈ T)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := exists_stream x.toList x.toList_length
    refine ⟨u, ?_, (henc u x hu).symm⟩
    rw [Set.mem_ofPred_eq, hu, (G.encoder_prefix 0 u l).1] at hx
    exact hx

end

variable [Field F] {G : LinearStateMachine F k n m}

/-- [Roth2006], Problem 14.12, part 2, p. 506. For a lossless machine each of the block codes has
dimension at least `(l - m) k`. The bound also holds for `l ≤ m`, where it is zero. -/
theorem le_finrank_pathCode (hG : G.encoder.Lossless) (T : Submodule F (Fin m → F)) (l : ℕ) :
    (l - m) * k ≤ Module.finrank F (G.pathCode T l) := by
  let ext : (Fin l → Fin k → F) →ₗ[F] (ℕ → Fin k → F) :=
    { toFun := fun c t => if h : t < l then c ⟨t, h⟩ else 0
      map_add' := fun c d => by funext t; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a c => by funext t; dsimp only [Pi.smul_apply]; split_ifs <;> simp }
  let S : (Fin l → Fin k → F) →ₗ[F] (Fin m → F) := LinearMap.fst F _ _ ∘ₗ G.pathMap l ∘ₗ ext
  let O : (Fin l → Fin k → F) →ₗ[F] (Fin l → Fin n → F) :=
    LinearMap.snd F _ _ ∘ₗ G.pathMap l ∘ₗ ext
  have hinj : Function.Injective (O.domRestrict (LinearMap.ker S)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨c, hc⟩ h0
    have hc : G.state 0 (ext c) l = 0 := hc
    have h0 (i : Fin l) : G.output 0 (ext c) i = 0 := congrFun h0 i
    have := G.encoder_lossless_iff.mp hG 0 (ext c) 0 l
        (hc.trans (G.state_zero l).symm) fun t ht => by
      rw [h0 ⟨t, ht⟩, output, G.state_zero]
      simp [label]
    refine Subtype.ext (funext fun i => ?_)
    have := this i i.isLt
    simpa [ext] using this
  have hle : LinearMap.range (O.domRestrict (LinearMap.ker S)) ≤ G.pathCode T l := by
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    have hc : G.state 0 (ext c) l = 0 := hc
    exact ⟨ext c, (hc.symm ▸ T.zero_mem : G.state 0 (ext c) l ∈ T), rfl⟩
  have h₁ := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj] at h₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker S
  have h₃ := (LinearMap.range S).finrank_le
  simp only [Module.finrank_pi_fintype, Module.finrank_self, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one] at h₂ h₃
  refine le_trans ?_ h₁
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have := Nat.le_mul_of_pos_right m hk
    rw [Nat.sub_mul]
    omega

/-- [Roth2006], Problem 14.23, p. 512. For every `l` there is a linear code of length `l n` and
dimension `(l - m) k` whose minimum distance is at least the free distance of a lossless machine.
So the free distance is at most the largest minimum distance of a linear code with these
parameters, for every `l > m`. -/
theorem exists_freeDist_le_minDist [DecidableEq F] (hG : G.encoder.Lossless) (l : ℕ) :
    ∃ C : Submodule F (Fin l × Fin n → F), Module.finrank F C = (l - m) * k ∧
      G.encoder.freeDist 0 ≤ minDist (C : Set (Fin l × Fin n → F)) := by
  obtain ⟨V, hV, hdim⟩ := Cslib.ForMathlib.Submodule.exists_submodule_le_finrank_eq
    (le_finrank_pathCode hG ⊥ l)
  let e := LinearEquiv.curry F F (Fin l) (Fin n)
  refine ⟨V.map e.symm.toLinearMap, (LinearEquiv.finrank_map_eq e.symm V).trans hdim, ?_⟩
  refine (G.encoder.freeDist_le_minDist_blockCode 0 0 l).trans (le_minDist_iff.mpr ?_)
  have hmem {x : Fin l × Fin n → F} (hx : x ∈ V.map e.symm.toLinearMap) :
      x ∈ concat id '' G.encoder.blockCode 0 {0} l := by
    obtain ⟨w, hw, rfl⟩ := hx
    have := (G.coe_pathCode ⊥ l).subset (hV hw)
    exact ⟨w, by simpa using this, rfl⟩
  exact fun x hx y hy => minDist_le_hammingDist (hmem hx) (hmem hy)

end LinearStateMachine

end Cslib.Code
