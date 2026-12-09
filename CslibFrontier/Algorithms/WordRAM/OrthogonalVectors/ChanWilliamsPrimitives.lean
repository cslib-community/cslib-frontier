/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsArith
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsCore
public import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
public import CslibFrontier.Computability.WordRAM.Realization.NatLog
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # `Memory.Prog` Pascal-monomial and AGHP-coefficient primitives
Verified `Memory.Prog` subroutines (`monomialVecProg`, `addSliceProg`, `buildMuCoeffProg`) built on
`ChanWilliamsArith` for [ChanWilliams2016]. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.BitString Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.MatrixMultiplication.Schonhage Finset
public section
private def layerModCoeffProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let mod2k := Prod.snd (Prod.fst d)
  let q := Prod.snd d
  if q = 0 then pure (1 % mod2k)
  else
    let pq ← powProg (2, q - 1)
    let r := pq % mod2k
    if q % 2 = 0 then pure r else pure ((mod2k - r) % mod2k)
private def LayerModCoeffSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop := let mod2k :=
  (Prod.snd (Prod.fst d)); let q := (Prod.snd d); 0 < mod2k ∧ Fits w 2 ∧ Fits w mod2k ∧ (q ≠ 0 →
  PowProgSafe w (2, q - 1) s ∧ (Memory.spec 0).clientResult s (powProg (2, q - 1)) = 2 ^ (q - 1) ∧
  (Memory.spec 0).clientState s (powProg (2, q - 1)) = s)
private theorem layerModCoeffProg_realizes : Realizes .exact layerModCoeffProg WordEncoding.encode
  WordEncoding.encode LayerModCoeffSafe (fun d _ => Prod.snd d + 4) := by
  unfold layerModCoeffProg
  realize [powProg_realizes]
  all_goals
    rcases d with ⟨⟨k, mod2k⟩, q⟩
    rcases h with ⟨hpos, h2, hmod, hq⟩
    dsimp only at *
    by_cases hq0 : q = 0
    · first | contradiction | (simp only [hq0, ↓reduceIte] at *; first | fits | omega)
    · obtain ⟨hpw, hr, hs⟩ := hq hq0
      have hrem_lt : 2 ^ (q - 1) % mod2k < mod2k := Nat.mod_lt _
       hpos
      simp only [ite_eq_right hq0, hr, hs] at *
      first | contradiction | assumption | omega
private theorem layerModCoeffProg_spec {w : ℕ} (k mod2k q : ℕ) (s : Memory.State) (hmod : mod2k = 2
  ^ k) (hqk : q ≤ k) (hfit : Fits w (2 ^ k + 4)) : LayerModCoeffSafe w ((k, mod2k), q) s ∧
  Memory.FramedTriple w s (layerModCoeffProg ((k, mod2k), q)) 0 ∅ fun r t => r = layerModCoeff k q ∧
  t = s := by
  have hpos : 0 < mod2k := hmod ▸ Nat.two_pow_pos k
  by_cases hq0 : q = 0
  · refine ⟨⟨hpos, hfit.of_le (by omega), hfit.of_le (by dsimp only; omega), fun h => absurd hq0 h⟩,
     ?_⟩
    subst hq0 hmod
    unfold layerModCoeffProg layerModCoeff
    dsimp only
    simp only [↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · have hpow_le : 2 ^ (q - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨hp_s, hp_tr⟩ := powProg_spec 2 (q - 1) s (hfit.of_le (by omega))
    obtain ⟨_, _, _, hp_res, hp_st⟩ := framedTriple_iff_realization.mp hp_tr
    refine ⟨⟨hpos,
     hfit.of_le (by omega), hfit.of_le (by dsimp only; omega), fun _ => ⟨hp_s, hp_res, hp_st⟩⟩, ?_⟩
    unfold layerModCoeffProg
    dsimp only
    rw [ite_eq_right hq0]
    refine (Memory.FramedTriple.call_eq
     hp_tr (Set.empty_subset _) (c₂ := 0) ?_).mono (by simp) fun _ _ => id
    unfold layerModCoeff
    rw
     [ite_eq_right hq0, hmod]
    split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
private structure GfMulArgs where (m pow2m modPoly b : ℕ)
private word_enc_structure encGfMulArgs : GfMulArgs where
  m : wordWords, pow2m : wordWords, modPoly : wordWords, b : wordWords
private instance : WordEncoding GfMulArgs := ⟨4, encGfMulArgs⟩
private structure GfMulState where (i acc cur : ℕ)
private word_enc_structure encGfMulState : GfMulState where
  i : wordWords, acc : wordWords, cur : wordWords
private instance : WordEncoding GfMulState := ⟨3, encGfMulState⟩
private def gfMulStep (q : GfMulArgs × GfMulState) : Memory.Prog GfMulState :=
  let g := (Prod.fst
    q)
  let st := (Prod.snd q)
  let acc' := (if (g.b >>> st.i) % 2 = 1 then st.acc ^^^ st.cur else
    st.acc)
  let doubled := (st.cur * 2)
  let cur' := (if doubled ≥ g.pow2m then doubled ^^^ g.modPoly
    else doubled)
  pure ⟨st.i + 1, acc', cur'⟩
private abbrev GfMulStepSafe (w : ℕ) (q : GfMulArgs × GfMulState) (_ : Memory.State) : Prop := let g
  := (Prod.fst q)
  let st := (Prod.snd q)
  Fits w 2 ∧ Fits w (st.i + 1) ∧ Fits w (st.acc ^^^ st.cur)
  ∧ Fits w (st.cur * 2) ∧ Fits w ((st.cur * 2) ^^^ g.modPoly)
private theorem gfMulStep_realizes : Realizes .exact gfMulStep WordEncoding.encode
  WordEncoding.encode GfMulStepSafe (fun _ _ => 0) := by
  unfold gfMulStep; realize; all_goals
    rcases d with ⟨g, st⟩
    rcases h with ⟨h2, hi1, hxor1, hdb, hxor2⟩
    dsimp only at *
    first
    | omega | exact h2.of_le (by omega)
private def gfMulWordProg (d : GfMulArgs × ℕ) : Memory.Prog ℕ := do
  let g := Prod.fst d
  let a := Prod.snd d
  let st ← iterate gfMulStep g g.m ⟨0, 0, a⟩
  pure st.acc
private def GfMulWordSafe (w : ℕ) (d : GfMulArgs × ℕ) (s : Memory.State) : Prop := iterationSafe
  gfMulStep GfMulStepSafe w (Prod.fst d) (Prod.fst d).m ⟨0, 0, Prod.snd d⟩ s
private theorem gfMulWordProg_realizes : Realizes .exact gfMulWordProg WordEncoding.encode
  WordEncoding.encode GfMulWordSafe (fun d _ => (Prod.fst d).m + 1) := by
  unfold gfMulWordProg; realize [gfMulStep_realizes]; all_goals first
    | exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
    | (simp only [iterationWork_zero]; omega)
private theorem gfMulWordProg_spec {w : ℕ} (g : GfMulArgs) (a : ℕ) (s : Memory.State) (hm : 2 ≤ g.m)
  (hp2 : g.pow2m = 2 ^ g.m) (hpoly : g.modPoly = 2 ^ g.m + 2 ^ (g.m / 2) + 1) (ha : a < 2 ^ g.m)
  (hfit : Fits w (4 * 2 ^ g.m + g.m + 8)) : GfMulWordSafe w (g, a) s ∧ Memory.FramedTriple w s
  (gfMulWordProg (g, a)) 0 ∅ fun r t => r = gfMulWord g.m a g.b ∧ r < 2 ^ g.m ∧ t = s := by
  let foldFn := fun (st : ℕ × ℕ) (i : ℕ) =>
    let acc := if (g.b >>> i) % 2 = 1 then st.1 ^^^ st.2 else st.1
    let doubled := st.2 * 2
    let cur := if doubled ≥ 2 ^ g.m then doubled ^^^ (2 ^ g.m + 2 ^ (g.m / 2) + 1) else doubled
    (acc, cur)
  have hpoly_lt : g.modPoly < 2 ^ (g.m + 1) := (by
   rw [hpoly, pow_succ]; have hhalf : 2 ^ (g.m / 2) + 1 < 2 ^ g.m := (by
     have h1 : 2 ^ (g.m / 2) + 2 ^ (g.m / 2) ≤ 2 ^ g.m :=
      (by rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)); have h2
      : 1 < 2 ^ (g.m / 2) := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right
      (by decide) (by omega)); omega); omega)
  have hloop := Memory.FramedTriple.iterate (body := gfMulStep) (safe := GfMulStepSafe)
    (w := w) (d := g) (c := 0) (n := g.m) (a₀ := ⟨0, 0, a⟩) (s := s) (S := ∅)
    (Q := fun st t =>
      st.acc = ((List.range g.m).foldl foldFn (0, a)).1 ∧ st.acc < 2 ^ g.m ∧ t = s)
    (fun k st t => t = s ∧ st.i = k ∧ st.acc < 2 ^ g.m ∧ st.cur < 2 ^ g.m ∧
      (st.acc, st.cur) = (List.range k).foldl foldFn (0, a))
    ⟨rfl, rfl, Nat.two_pow_pos g.m, ha, rfl⟩
    (fun k hk st t ⟨ht, hik, hacc_lt, hcur_lt, hfold⟩ _ => by
      subst t
      have hxor1_lt : st.acc ^^^ st.cur < 2 ^ g.m := Nat.xor_lt_two_pow hacc_lt hcur_lt
      have hdb_lt : st.cur * 2 < 2 ^ (g.m + 1) := (by rw [pow_succ]; omega)
      have hxor2_lt : (st.cur
       * 2) ^^^ g.modPoly < 2 ^ (g.m + 1) := Nat.xor_lt_two_pow hdb_lt hpoly_lt
      have h2p1 : 2 ^
       (g.m + 1) = 2 * 2 ^ g.m := (by rw [pow_succ]; ring)
      refine ⟨⟨hfit.of_le (by omega),
       hfit.of_le (by dsimp only; rw [hik]; omega), hfit.of_le (by dsimp only; omega), hfit.of_le
       (by dsimp only; omega), hfit.of_le (by dsimp only; omega)⟩, ?_⟩
      unfold gfMulStep
      dsimp
       only
      rw [hik, hp2, hpoly]
      have hacc'_lt : (if (g.b >>> k) % 2 = 1 then st.acc ^^^ st.cur
       else st.acc) < 2 ^ g.m := (by split_ifs <;> [exact hxor1_lt; exact hacc_lt])
      have hcur'_lt : (if st.cur * 2 ≥ 2 ^ g.m then
          (st.cur * 2) ^^^ (2 ^ g.m + 2 ^ (g.m / 2) + 1) else st.cur * 2) < 2 ^ g.m := by
        split_ifs with hge
        · have hr : st.cur * 2 - 2 ^ g.m < 2 ^ g.m := (by omega)
          have hs : 2 ^ (g.m / 2) + 1 < 2 ^
           g.m := (by rw [hpoly] at hpoly_lt; rw [pow_succ] at hpoly_lt; omega)
          have heq : st.cur *
           2 = 2 ^ g.m + (st.cur * 2 - 2 ^ g.m) := (by omega)
          have hxor_eq : (2 ^ g.m + (st.cur * 2 - 2 ^ g.m)) ^^^ (2 ^ g.m + (2 ^ (g.m / 2) + 1)) =
              (st.cur * 2 - 2 ^ g.m) ^^^ (2 ^ (g.m / 2) + 1) := by
            refine Nat.eq_of_testBit_eq fun idx => ?_
            rw [Nat.testBit_xor, Nat.testBit_xor]
            have htb : ∀ u < 2 ^ g.m, (2 ^ g.m + u).testBit idx =
                (decide (idx = g.m) || u.testBit idx) := by
              intro u hu
              have : 2 ^ g.m + u = 2 ^ g.m * 1 + u := (by ring)
              rw [this,
               Nat.testBit_two_pow_mul_add _ hu]
              by_cases hlt_i : idx < g.m
              · simp [hlt_i, show idx ≠ g.m by omega]
              · have hut : u.testBit idx = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu
                 (Nat.pow_le_pow_right (by decide) (by omega)))
                rw [hut, Bool.or_false]
                by_cases heq_i : idx = g.m
                · subst heq_i
                  simp [Nat.testBit_zero]
                · have h1lt : 1 < 2 ^ (idx - g.m) := lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
                   (Nat.pow_le_pow_right (by decide) (by omega))
                  simp [hlt_i, heq_i,
                   Nat.testBit_lt_two_pow h1lt]
            rw [htb _ hr, htb _ hs]
            by_cases heq_i : idx = g.m
            · subst heq_i
              simp [Nat.testBit_lt_two_pow hr, Nat.testBit_lt_two_pow hs]
            · simp [heq_i]
          rw [heq, Nat.add_assoc, hxor_eq]
          exact Nat.xor_lt_two_pow hr hs
        · omega
      refine Memory.FramedTriple.pure ⟨rfl, rfl, hacc'_lt, hcur'_lt, ?_⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hfold])
    (fun st t ⟨ht, _, hacc_lt, _, hfold⟩ _ => ⟨congrArg Prod.fst hfold, hacc_lt, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold gfMulWordProg
  have htr0 := htr.mono (c'
   := 0) (by simp) fun _ _ => id
  refine (Memory.FramedTriple.call htr0 subset_rfl fun _ _ h _ =>
   Memory.FramedTriple.pure (c := 0) h).mono (by simp) fun _ _ => id
private def gfDotStep (q : ℕ × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let prod := (Prod.fst q)
  let i :=
  (Prod.fst (Prod.snd q)); let acc := (Prod.snd (Prod.snd q)); pure (i + 1, acc ^^^ ((prod >>> i) %
  2))
private abbrev GfDotStepSafe (w : ℕ) (q : ℕ × (ℕ × ℕ)) (_ : Memory.State) : Prop := let prod :=
  (Prod.fst q); let i := (Prod.fst (Prod.snd q)); let acc := (Prod.snd (Prod.snd q)); Fits w 2 ∧
  Fits w (i + 1) ∧ Fits w (acc ^^^ ((prod >>> i) % 2))
private theorem gfDotStep_realizes : Realizes .exact gfDotStep WordEncoding.encode
  WordEncoding.encode GfDotStepSafe (fun _ _ => 0) := by
  unfold gfDotStep; realize; all_goals
    rcases d with ⟨prod, ⟨i, acc⟩⟩
    rcases h with ⟨h2, hi1, hxor⟩
    dsimp only at *
    omega
private def gfDotBitProg (d : ℕ × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let m := Prod.fst d
  let prod := Prod.fst (Prod.snd d) &&& Prod.snd (Prod.snd d)
  let st ← iterate gfDotStep prod m (0, 0)
  pure (Prod.snd st % 2)
private def GfDotBitSafe (w : ℕ) (d : ℕ × (ℕ × ℕ)) (s : Memory.State) : Prop := let prod :=
  (Prod.fst (Prod.snd d) &&& Prod.snd (Prod.snd d)); Fits w 2 ∧ Fits w prod ∧ iterationSafe
  gfDotStep GfDotStepSafe w prod (Prod.fst d) (0, 0) s
private theorem gfDotBitProg_realizes : Realizes .exact gfDotBitProg WordEncoding.encode
  WordEncoding.encode GfDotBitSafe (fun d _ => Prod.fst d + 2) := by
  unfold gfDotBitProg; realize [gfDotStep_realizes]; all_goals
    rcases d with ⟨m, ⟨u, v⟩⟩
    rcases h with ⟨h2, hprod, hit⟩
    dsimp only at *
    first
    | omega
    | (simp only [iterationWork_zero]; omega)
private theorem gfDotBitProg_spec {w : ℕ} (m u v : ℕ) (s : Memory.State) (hu : u < 2 ^ m) (hfit :
  Fits w (2 ^ m + m + 8)) : GfDotBitSafe w (m, (u, v)) s ∧ Memory.FramedTriple w s (gfDotBitProg (m,
  (u, v))) 0 ∅ fun r t => r = gfDotBit m u v ∧ t = s := by
  have h1m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  set prod := u &&& v
  have hprod_lt : prod < 2 ^ m :=
   (by dsimp only [prod]; rw [Nat.and_comm]; exact Nat.and_lt_two_pow v hu)
  let foldFn := fun (acc i : ℕ) => acc ^^^ ((prod >>> i) % 2)
  have hloop := Memory.FramedTriple.iterate (body := gfDotStep) (safe := GfDotStepSafe) (w := w)
    (d := prod) (c := 0) (n := m) (a₀ := (0, 0)) (s := s) (S := ∅)
    (Q := fun st t => Prod.snd st = (List.range m).foldl foldFn 0 ∧ t = s)
    (fun k st t => t = s ∧ Prod.fst st = k ∧ Prod.snd st < 2 ∧
      Prod.snd st = (List.range k).foldl foldFn 0)
    ⟨rfl, rfl, by decide, rfl⟩
    (fun k hk st t ⟨ht, hfk, hsk_lt, hfold⟩ _ => by
      subst t
      have hb_lt : (prod >>> k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hxor_lt :
        Prod.snd st ^^^ ((prod >>> k) % 2) < 2 := Nat.xor_lt_two_pow (n := 1) hsk_lt hb_lt
      refine
        ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; rw [hfk]; omega), hfit.of_le
        (by dsimp only; rw [hfk]; omega)⟩, ?_⟩
      unfold gfDotStep
      dsimp only
      rw [hfk]
      refine
        Memory.FramedTriple.pure ⟨rfl, rfl, hxor_lt, ?_⟩
      rw [List.range_succ, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ← hfold])
    (fun st t ⟨ht, _, _, hfold⟩ _ => ⟨hfold, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
   hsafe⟩, ?_⟩
  unfold gfDotBitProg
  have htr0 := htr.mono (c' := 0) (by simp) fun _ _ => id
  refine
   (Memory.FramedTriple.call htr0 subset_rfl fun _ _ ⟨hf, ht⟩ _ => Memory.FramedTriple.pure (c := 0)
   ⟨(by rw [hf]; rfl), ht⟩).mono (by simp) fun _ _ => id
/-- Prefix sum of binomial coefficients `∑ r ∈ range q, d.choose r`. -/
@[expose] def layerOffset (d q : ℕ) : ℕ := ∑ r ∈ Finset.range q, d.choose r
private theorem layerOffset_zero (d : ℕ) : layerOffset d 0 = 0 := by simp [layerOffset]
private theorem layerOffset_succ (d q : ℕ) : layerOffset d (q + 1) = layerOffset d q + d.choose q :=
  Finset.sum_range_succ _ _
private theorem length_flatten_layers (d M : ℕ) (f : ℕ → List ℕ) (hf : ∀ q, (f q).length = d.choose
  q) : ((List.range M).map f).flatten.length = layerOffset d M := by
  induction M with
  | zero => simp [layerOffset]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
     List.map_singleton, List.flatten_singleton, ih, hf M, layerOffset_succ]
private theorem getElem_flatten_layers {d M : ℕ} (f : ℕ → List ℕ)
    (hf : ∀ q, (f q).length = d.choose q) {q i : ℕ} (hq : q < M) (hi : i < d.choose q) :
    (((List.range M).map f).flatten)[layerOffset d q + i]'(by
      rw [length_flatten_layers d M f hf]; have hsub : layerOffset d (q + 1) ≤ layerOffset d M :=
       Finset.sum_le_sum_of_subset (Finset.range_mono hq); rw [layerOffset_succ] at hsub
      omega) = (f q)[i]'(by rw [hf]; exact hi) := by
  induction M with
  | zero => omega
  | succ M ih =>
    have hlenM : ((List.range M).map f).flatten.length = layerOffset d M := length_flatten_layers d
     M f hf
    simp only [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
     List.flatten_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
    · have hsub : layerOffset d (q + 1) ≤ layerOffset d M := Finset.sum_le_sum_of_subset
       (Finset.range_mono hlt)
      rw [layerOffset_succ] at hsub
      rw [List.getElem_append_left
       (by rw [hlenM]; omega)]
      exact ih hlt
    · rw [List.getElem_append_right (by rw [hlenM]; omega)]
      simp only [hlenM,
       Nat.add_sub_cancel_left]
private theorem exists_layer_decomp {d M idx : ℕ} (hidx : idx < layerOffset d M) : ∃ q < M, ∃ i <
  d.choose q, idx = layerOffset d q + i := by
  induction M with
  | zero => simp [layerOffset] at hidx
  | succ M ih =>
    rw [layerOffset_succ] at hidx
    by_cases hlt : idx < layerOffset d M
    · obtain ⟨q, hq, i, hi, heq⟩ := ih hlt
      exact ⟨q, Nat.lt_succ_of_lt hq, i, hi, heq⟩
    · exact ⟨M, Nat.lt_succ_self M, idx - layerOffset d M, (by omega), (by omega)⟩
private structure CopyScaleArgs where (src dst scale len : ℕ)
private word_enc_structure encCopyScaleArgs : CopyScaleArgs where
  src : wordWords, dst : wordWords, scale : wordWords, len : wordWords
private instance : WordEncoding CopyScaleArgs := ⟨4, encCopyScaleArgs⟩
private def copyScaleStep (q : CopyScaleArgs × ℕ) : Memory.Prog ℕ := do
  let c := Prod.fst q
  let i := Prod.snd q
  let v ← Memory.read (c.src + i)
  Memory.write (c.dst + i) (c.scale * v)
  pure (i + 1)
private abbrev CopyScaleStepSafe (w : ℕ) (q : CopyScaleArgs × ℕ) (s : Memory.State) : Prop := let c
  := (Prod.fst q)
  let i := (Prod.snd q)
  Fits w (c.src + i) ∧ Fits w (c.dst + i) ∧ Fits w (i + 1) ∧
  Fits w (c.scale * s.mem (c.src + i))
private theorem copyScaleStep_realizes : Realizes .exact copyScaleStep WordEncoding.encode
  WordEncoding.encode CopyScaleStepSafe (fun _ _ => 0) := by
  unfold copyScaleStep; realize; all_goals first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
private def copyScaleSliceProg (c : CopyScaleArgs) : Memory.Prog Unit := do
  let _ ← iterate copyScaleStep c c.len 0
  pure ()
private def CopyScaleSafe (w : ℕ) (c : CopyScaleArgs) (s : Memory.State) : Prop := iterationSafe
  copyScaleStep CopyScaleStepSafe w c c.len 0 s
private theorem copyScaleSliceProg_realizes : Realizes .exact copyScaleSliceProg WordEncoding.encode
  WordEncoding.encode CopyScaleSafe (fun _ _ => 0) := by
  unfold copyScaleSliceProg
  realize [copyScaleStep_realizes]
  exact iterationSafe_imp h (fun _ =>
   rfl) (fun _ _ hs => hs)
private theorem copyScaleSliceProg_spec {w : ℕ} (c : CopyScaleArgs) (B : ℕ) (s : Memory.State)
  (hdisj : c.src + c.len ≤ c.dst ∨ c.dst + c.len ≤ c.src) (hfrS : c.src + c.len ≤ s.frontier) (hfrD
  : c.dst + c.len ≤ s.frontier) (hB : ∀ i < c.len, s.mem (c.src + i) ≤ B) (hfit : Fits w (c.scale *
  B + s.frontier + c.len + 4)) : CopyScaleSafe w c s ∧ Memory.FramedTriple w s (copyScaleSliceProg
  c) (2 * c.len) (Set.Ico c.dst (c.dst + c.len)) fun _ t => t.frontier = s.frontier ∧ ∀ i < c.len,
  t.mem (c.dst + i) = c.scale * s.mem (c.src + i) := by
  let S : Set ℕ := Set.Ico c.dst (c.dst + c.len)
  have hloop := Memory.FramedTriple.iterate (body := copyScaleStep) (safe := CopyScaleStepSafe)
    (w := w) (d := c) (c := 2) (n := c.len) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      ∀ i < c.len, t.mem (c.dst + i) = c.scale * s.mem (c.src + i))
    (fun k cur t => t.frontier = s.frontier ∧ cur = k ∧
      ∀ i < k, t.mem (c.dst + i) = c.scale * s.mem (c.src + i))
    ⟨rfl, rfl, fun _ h => by omega⟩
    (fun k hk cur t ⟨htfr, hcur, hdone⟩ ⟨_, hframe⟩ => by
      subst cur
      have hsrc_k : t.mem (c.src + k) = s.mem (c.src + k) := hframe _ (by omega)
       (by dsimp only [S]; rcases hdisj with h | h <;> simp <;> omega)
      have hmul_le : c.scale *
       s.mem (c.src + k) ≤ c.scale * B := Nat.mul_le_mul_left c.scale (hB k hk)
      refine ⟨⟨hfit.of_le
       (by dsimp only; omega), hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
       (by dsimp only; rw [hsrc_k]; exact hfit.of_le (by omega))⟩, ?_⟩
      unfold copyScaleStep
      dsimp
       only
      refine (Memory.FramedTriple.read_bind (by omega) (c := 1) ?_).mono (by omega) fun _ _
       => id
      rw [hsrc_k]
      refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k +
       1)) (by omega) (hfit.of_le (by omega)) (show c.dst + k ∈ S from ⟨(by omega), (by omega)⟩)
       (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
      refine ⟨htfr, rfl, fun
       i hi => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hdone i hlt
      · rw [Function.update_self])
    (fun _ t ⟨htfr, _, hdone⟩ _ => ⟨htfr, hdone⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold copyScaleSliceProg
  refine
   (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0) h).mono
   (by omega) fun _ _ => id
/-- Arguments to `monomialVecProg`. -/
structure MonomialVecArgs where
  /-- Base address of `d`-bit vector (`0`/`1` words). -/
  vecBase : ℕ
  /-- Ambient dimension `d`. -/
  d : ℕ
  /-- Maximum monomial degree `k`. -/
  k : ℕ
  /-- Output/current layer buffer of size `monomialCount d k`. -/
  srcBase : ℕ
  /-- Ping-pong scratch buffer of size `monomialCount d k`. -/
  dstBase : ℕ
  /-- Layer-length buffer of size `k + 1` receiving `q ↦ d.choose q`. -/
  lenBase : ℕ
  /-- Ping-pong layer-length buffer of size `k + 1`. -/
  nextLenBase : ℕ
/-- Word-level encoding of `MonomialVecArgs`. -/
word_enc_structure encMonomialVecArgs : MonomialVecArgs where
  vecBase : wordWords, d : wordWords, k : wordWords,
  srcBase : wordWords, dstBase : wordWords, lenBase : wordWords, nextLenBase : wordWords
instance : WordEncoding MonomialVecArgs := ⟨7, encMonomialVecArgs⟩
private structure PascalLayerEnv where (srcBase dstBase lenBase nextLenBase bit : ℕ)
private word_enc_structure encPascalLayerEnv : PascalLayerEnv where
  srcBase : wordWords, dstBase : wordWords, lenBase : wordWords,
  nextLenBase : wordWords, bit : wordWords
private instance : WordEncoding PascalLayerEnv := ⟨5, encPascalLayerEnv⟩
private structure PascalLayerState where (q prevOff dstOff : ℕ)
private word_enc_structure encPascalLayerState : PascalLayerState where
  q : wordWords, prevOff : wordWords, dstOff : wordWords
private instance : WordEncoding PascalLayerState := ⟨3, encPascalLayerState⟩
private def pascalLayerStep (p : PascalLayerEnv × PascalLayerState) :
    Memory.Prog PascalLayerState := do
  let e := Prod.fst p
  let st := Prod.snd p
  let prevLen ← Memory.read (e.lenBase + st.q)
  let curLen ← Memory.read (e.lenBase + (st.q + 1))
  let curOff := st.prevOff + prevLen
  copyScaleSliceProg ⟨e.srcBase + curOff, e.dstBase + st.dstOff, 1, curLen⟩
  copyScaleSliceProg ⟨e.srcBase + st.prevOff, e.dstBase + st.dstOff + curLen, e.bit, prevLen⟩
  Memory.write (e.nextLenBase + (st.q + 1)) (curLen + prevLen)
  pure ⟨st.q + 1, curOff, st.dstOff + curLen + prevLen⟩
private def PascalLayerStepSafe (w : ℕ) (p : PascalLayerEnv × PascalLayerState) (s : Memory.State) :
  Prop := let e := (Prod.fst p)
  let st := (Prod.snd p)
  let prevLen := (s.mem (e.lenBase + st.q))
  let curLen := (s.mem (e.lenBase + (st.q + 1)))
  let curOff := (st.prevOff + prevLen)
  let c1 :
  CopyScaleArgs := (⟨e.srcBase + curOff, e.dstBase + st.dstOff, 1, curLen⟩)
  let s1 := ((Memory.spec
  0).clientState s (copyScaleSliceProg c1))
  let c2 : CopyScaleArgs := (⟨e.srcBase + st.prevOff,
  e.dstBase + st.dstOff + curLen, e.bit, prevLen⟩)
  Fits w 1 ∧ Fits w (st.q + 1) ∧ Fits w (e.lenBase
  + (st.q + 1)) ∧ Fits w (e.srcBase + curOff) ∧ Fits w (e.dstBase + st.dstOff + curLen) ∧ Fits w
  (e.nextLenBase + (st.q + 1)) ∧ Fits w (st.dstOff + curLen + prevLen) ∧ CopyScaleSafe w c1 s ∧
  CopyScaleSafe w c2 s1
private theorem pascalLayerStep_realizes : Realizes .exact pascalLayerStep WordEncoding.encode
  WordEncoding.encode PascalLayerStepSafe (fun _ _ => 0) := by
  unfold pascalLayerStep; realize [copyScaleSliceProg_realizes]; all_goals
    rcases d with ⟨e, st⟩
    rcases h with ⟨h1, hq1, hlen1, hsrc, hdst, hnlen, hdoff, hc1, hc2⟩
    dsimp
     only at *
    first
    | exact h1 | exact hq1 | exact hlen1 | exact hsrc | exact hdst | exact hnlen | exact hdoff
    | exact hc1 | exact hc2 | exact hlen1.of_le (by omega) | exact hsrc.of_le (by omega)
    | exact hdst.of_le (by omega) | exact hdoff.of_le (by omega)
private def pascalCoordStep (p : MonomialVecArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := (Prod.fst p)
  let d' := (Prod.fst (Prod.snd p))
  let bit ← (Memory.read (a.vecBase +
   d'))
  Memory.write a.dstBase 1
  Memory.write a.nextLenBase 1
  let st ← (iterate pascalLayerStep
   ⟨a.srcBase, a.dstBase, a.lenBase, a.nextLenBase, bit⟩ a.k ⟨0, 0, 1⟩)
  copyScaleSliceProg
   ⟨a.nextLenBase, a.lenBase, 1, a.k + 1⟩
  copyScaleSliceProg ⟨a.dstBase, a.srcBase, 1, st.dstOff⟩
  pure (d' + 1, st.dstOff)
private def PascalCoordStepSafe (w : ℕ) (p : MonomialVecArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := (Prod.fst p)
  let d' := (Prod.fst (Prod.snd p))
  let bit := (s.mem (a.vecBase + d'))
  let
  s1 : Memory.State := (⟨Function.update (Function.update s.mem a.dstBase 1) a.nextLenBase 1,
  s.frontier⟩)
  let env : PascalLayerEnv := (⟨a.srcBase, a.dstBase, a.lenBase, a.nextLenBase, bit⟩)
  let loopProg := (iterate pascalLayerStep env a.k ⟨0, 0, 1⟩)
  let st := ((Memory.spec
  0).clientResult s1 loopProg)
  let s2 := ((Memory.spec 0).clientState s1 loopProg)
  let cLen :
  CopyScaleArgs := (⟨a.nextLenBase, a.lenBase, 1, a.k + 1⟩)
  let s3 := ((Memory.spec 0).clientState
  s2 (copyScaleSliceProg cLen))
  let cVec : CopyScaleArgs := (⟨a.dstBase, a.srcBase, 1, st.dstOff⟩)
  Fits w 1 ∧ Fits w (a.vecBase + d') ∧ Fits w (d' + 1) ∧ Fits w (a.k + 1) ∧ iterationSafe
  pascalLayerStep PascalLayerStepSafe w env a.k ⟨0, 0, 1⟩ s1 ∧ CopyScaleSafe w cLen s2 ∧
  CopyScaleSafe w cVec s3
private theorem pascalCoordStep_realizes : Realizes .exact pascalCoordStep WordEncoding.encode
  WordEncoding.encode PascalCoordStepSafe (fun p _ => (Prod.fst p).k + 1) := by
  unfold pascalCoordStep; realize [pascalLayerStep_realizes, copyScaleSliceProg_realizes]; all_goals
    rcases d with ⟨a, ⟨d', tot⟩⟩
    rcases h with ⟨h1, hvb, hd1, hk1, hit, hcl, hcv⟩
    dsimp only at *
    first
    | exact h1 | exact hvb | exact hd1 | exact hk1 | exact hcl | exact hcv
    | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => hs)
/-- Compute `monomialVec d k x` into `srcBase` and layer sizes `d.choose q` into `lenBase`. -/
def monomialVecProg (a : MonomialVecArgs) : Memory.Prog ℕ := do
  zeroFillProg (a.lenBase, a.k + 1)
  Memory.write a.lenBase 1
  Memory.write a.srcBase 1
  let res ← iterate pascalCoordStep a a.d (0, 1)
  pure (Prod.snd res)
/-- Realization safety for `monomialVecProg`. -/
def MonomialVecSafe (w : ℕ) (a : MonomialVecArgs) (s : Memory.State) : Prop := let s1 :=
  ((Memory.spec 0).clientState s (zeroFillProg (a.lenBase, a.k + 1))); let s2 : Memory.State :=
  (⟨Function.update (Function.update s1.mem a.lenBase 1) a.srcBase 1, s1.frontier⟩); Fits w 1 ∧ Fits
  w (a.k + 1) ∧ ZeroFillSafe w (a.lenBase, a.k + 1) s ∧ iterationSafe pascalCoordStep
  PascalCoordStepSafe w a a.d (0, 1) s2
/-- Uniform `Realizes .exact` certificate for `monomialVecProg`. -/
theorem monomialVecProg_realizes : Realizes .exact monomialVecProg WordEncoding.encode
  WordEncoding.encode MonomialVecSafe (fun a _ => a.d * (a.k + 2) + 2) := by
  unfold monomialVecProg; realize [zeroFillProg_realizes, pascalCoordStep_realizes]; all_goals
    rcases h with ⟨h1, hk1, hzf, hit⟩
    first
    | fits | exact hzf | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => hs)
    | (rw [iterationWork_fst (f := fun x : MonomialVecArgs => x.k + 1)]; nlinarith)
private theorem layerOffset_le_monomialCount {d k d' q : ℕ} (hd' : d' ≤ d) (hq : q ≤ k + 1) :
    layerOffset d' q ≤ monomialCount d k :=
  (Finset.sum_le_sum_of_subset (Finset.range_mono hq)).trans
    (Finset.sum_le_sum fun r _ => Nat.choose_le_choose r hd')
private theorem pascalLayer_dst_post {d' q bit : ℕ} (a : MonomialVecArgs) (x : Fin a.d → Bool)
    (u u1 u2 : Memory.State) (hd' : d' < a.d) (hqk : q < a.k)
    (hl1 : a.srcBase + monomialCount a.d a.k ≤ a.dstBase)
    (hl2 : a.dstBase + monomialCount a.d a.k ≤ a.lenBase)
    (hl3 : a.lenBase + (a.k + 1) ≤ a.nextLenBase) (hfr : a.nextLenBase + (a.k + 1) ≤ u.frontier)
    (hu1_fr : u1.frontier = u.frontier) (hbit_mem : bit = (x ⟨d', hd'⟩).toNat)
    (hu_src : ∀ r ≤ a.k, ∀ i (hi : i < d'.choose r), u.mem (a.srcBase + (layerOffset d' r + i)) =
      (monomialLayer d' (fun j : Fin d' => x ⟨j.val, lt_trans j.isLt hd'⟩) r)[i]'(by
        rw [length_monomialLayer]; exact hi))
    (hdst_done : ∀ r ≤ q, ∀ i (hi : i < (d' + 1).choose r),
      u.mem (a.dstBase + (layerOffset (d' + 1) r + i)) =
        (monomialLayer (d' + 1) (fun j : Fin (d' + 1) =>
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩) r)[i]'(by
          rw [length_monomialLayer]; exact hi))
    (c1 c2 : CopyScaleArgs)
    (hc1_eq : c1 = ⟨a.srcBase + (layerOffset d' q + d'.choose q),
      a.dstBase + layerOffset (d' + 1) (q + 1), 1, d'.choose (q + 1)⟩)
    (hc2_eq : c2 = ⟨a.srcBase + layerOffset d' q,
      a.dstBase + layerOffset (d' + 1) (q + 1) + d'.choose (q + 1), bit, d'.choose q⟩)
    (hmod_c1 : Memory.Modifies (Set.Ico c1.dst (c1.dst + c1.len)) u u1)
    (hc1_mem : ∀ i < c1.len, u1.mem (c1.dst + i) = c1.scale * u.mem (c1.src + i))
    (hmod_c2 : Memory.Modifies (Set.Ico c2.dst (c2.dst + c2.len)) u1 u2)
    (hu2_mem : ∀ i < c2.len, u2.mem (c2.dst + i) = c2.scale * u1.mem (c2.src + i))
    (r : ℕ) (hr : r ≤ q + 1) (i : ℕ) (hi : i < (d' + 1).choose r) :
    Function.update u2.mem (a.nextLenBase + (q + 1)) (d'.choose (q + 1) + d'.choose q)
      (a.dstBase + (layerOffset (d' + 1) r + i)) =
      (monomialLayer (d' + 1) (fun j : Fin (d' + 1) =>
        x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩) r)[i]'(by
        rw [length_monomialLayer]; exact hi) := by
  subst hc1_eq hc2_eq
  dsimp only at hmod_c1 hmod_c2 hc1_mem hu2_mem
  have hrb0 := layerOffset_le_monomialCount (k := a.k) (by omega : d' + 1 ≤ a.d)
    (show r + 1 ≤ a.k + 1 by omega)
  have hqb := layerOffset_le_monomialCount (k := a.k) hd'.le (show q + 1 ≤ a.k + 1 by omega)
  have hdst_b := layerOffset_le_monomialCount (k := a.k) (by omega : d' + 1 ≤ a.d)
    (show q + 2 ≤ a.k + 1 by omega)
  have hcs : (d' + 1).choose (q + 1) = d'.choose q + d'.choose (q + 1) := Nat.choose_succ_succ d' q
  rw [layerOffset_succ] at hrb0 hqb
  rw [layerOffset_succ, hcs] at hdst_b
  rw [Function.update_of_ne (by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hr) with hlt | rfl
  · have hrb : layerOffset (d' + 1) r + i < layerOffset (d' + 1) (q + 1) := by
      have h1 : layerOffset (d' + 1) (r + 1) ≤ layerOffset (d' + 1) (q + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [layerOffset_succ] at h1
      omega
    rw [hmod_c2.2 _ (by rw [hu1_fr]; omega) (by simp; omega),
      hmod_c1.2 _ (by omega) (by simp; omega)]
    exact hdst_done r (by omega) i hi
  · simp only [monomialLayer]
    have hlast_eq : (x ⟨(Fin.last d').val, Nat.lt_of_lt_of_le (Fin.last d').isLt hd'⟩).toNat =
        bit := hbit_mem.symm
    by_cases hi_left : i < d'.choose (q + 1)
    · rw [hmod_c2.2 _ (by rw [hu1_fr]; omega) (by simp only [Set.mem_Ico]; omega),
        show a.dstBase + (layerOffset (d' + 1) (q + 1) + i) =
          a.dstBase + layerOffset (d' + 1) (q + 1) + i by ring,
        hc1_mem i hi_left, one_mul, Nat.add_assoc, ← layerOffset_succ,
        hu_src (q + 1) (by omega) i hi_left,
        List.getElem_append_left (by rw [length_monomialLayer]; exact hi_left)]
      rfl
    · set j := i - d'.choose (q + 1)
      have hj_lt : j < d'.choose q := by omega
      rw [show a.dstBase + (layerOffset (d' + 1) (q + 1) + i) =
          a.dstBase + layerOffset (d' + 1) (q + 1) + d'.choose (q + 1) + j by omega,
        hu2_mem j hj_lt, Nat.add_assoc,
        hmod_c1.2 _ (by omega) (by simp only [Set.mem_Ico]; omega),
        hu_src q (by omega) j hj_lt,
        List.getElem_append_right (by rw [length_monomialLayer]; omega)]
      simp only [length_monomialLayer, List.getElem_map, hlast_eq]
      rfl
private theorem pascalLayer_offsets_le {d k d' q : ℕ} (hd' : d' < d) (hqk : q < k) :
    layerOffset d' q + d'.choose q ≤ monomialCount d k ∧
    layerOffset d' q + d'.choose q + d'.choose (q + 1) ≤ monomialCount d k ∧
    layerOffset (d' + 1) (q + 1) + (d'.choose q + d'.choose (q + 1)) ≤ monomialCount d k ∧
    1 ≤ monomialCount d k := by
  have h1 := layerOffset_le_monomialCount (k := k) hd'.le (show q + 1 ≤ k + 1 by omega)
  have h2 := layerOffset_le_monomialCount (k := k) hd'.le (show q + 2 ≤ k + 1 by omega)
  have h3 := layerOffset_le_monomialCount (k := k) (by omega : d' + 1 ≤ d)
    (show q + 2 ≤ k + 1 by omega)
  rw [layerOffset_succ] at h1
  rw [layerOffset_succ, layerOffset_succ] at h2
  rw [layerOffset_succ, Nat.choose_succ_succ] at h3
  have hM : 1 ≤ monomialCount d k := by
    unfold monomialCount
    rw [Finset.sum_range_succ']
    simp
  exact ⟨h1, h2, h3, hM⟩

private theorem pascalLayerStep_body_spec {w d' q : ℕ} (a : MonomialVecArgs) (x : Fin a.d → Bool)
    (s t u : Memory.State) (hd' : d' < a.d) (hqk : q < a.k) (bit : ℕ)
    (hl1 : a.srcBase + monomialCount a.d a.k ≤ a.dstBase)
    (hl2 : a.dstBase + monomialCount a.d a.k ≤ a.lenBase)
    (hl3 : a.lenBase + (a.k + 1) ≤ a.nextLenBase)
    (hfr : a.nextLenBase + (a.k + 1) ≤ s.frontier)
    (hfit : Fits w (s.frontier + 2 * monomialCount a.d a.k + a.d + a.k + 16))
    (hbit_mem : bit = (x ⟨d', hd'⟩).toNat)
    (hlen_inv : ∀ r ≤ a.k, t.mem (a.lenBase + r) = d'.choose r)
    (hsrc_inv : ∀ r ≤ a.k, ∀ i (hi : i < d'.choose r),
      t.mem (a.srcBase + (layerOffset d' r + i)) =
        (monomialLayer d' (fun j : Fin d' => x ⟨j.val, lt_trans j.isLt hd'⟩) r)[i]'(by
          rw [length_monomialLayer]; exact hi))
    (htfr : t.frontier = s.frontier) (hufr : u.frontier = s.frontier)
    (hu_frame : ∀ z < t.frontier,
      z ∉ Set.Ico a.dstBase (a.dstBase + monomialCount a.d a.k) ∪
        Set.Ico a.nextLenBase (a.nextLenBase + (a.k + 1)) →
      u.mem z = (Function.update (Function.update t.mem a.dstBase 1) a.nextLenBase 1) z)
    (hnlen_done : ∀ r ≤ q, u.mem (a.nextLenBase + r) = (d' + 1).choose r)
    (hdst_done : ∀ r ≤ q, ∀ i (hi : i < (d' + 1).choose r),
      u.mem (a.dstBase + (layerOffset (d' + 1) r + i)) =
        (monomialLayer (d' + 1) (fun j : Fin (d' + 1) =>
          x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩) r)[i]'(by
          rw [length_monomialLayer]; exact hi)) :
    let M := monomialCount a.d a.k
    let env : PascalLayerEnv := ⟨a.srcBase, a.dstBase, a.lenBase, a.nextLenBase, bit⟩
    let S_inner : Set ℕ :=
      Set.Ico a.dstBase (a.dstBase + M) ∪ Set.Ico a.nextLenBase (a.nextLenBase + (a.k + 1))
    let lst : PascalLayerState := ⟨q, layerOffset d' q, layerOffset (d' + 1) (q + 1)⟩
    PascalLayerStepSafe w (env, lst) u ∧
    Memory.FramedTriple w u (pascalLayerStep (env, lst)) (4 * M + 3) S_inner fun lst' u' =>
      u'.frontier = s.frontier ∧ lst'.q = q + 1 ∧ lst'.prevOff = layerOffset d' (q + 1) ∧
      lst'.dstOff = layerOffset (d' + 1) (q + 2) ∧
      (∀ r ≤ q + 1, u'.mem (a.nextLenBase + r) = (d' + 1).choose r) ∧
      (∀ r ≤ q + 1, ∀ i (hi : i < (d' + 1).choose r),
        u'.mem (a.dstBase + (layerOffset (d' + 1) r + i)) =
          (monomialLayer (d' + 1) (fun j : Fin (d' + 1) =>
            x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩) r)[i]'(by
            rw [length_monomialLayer]; exact hi)) := by
  intro M env S_inner lst
  let xPref : Fin d' → Bool := fun j => x ⟨j.val, lt_trans j.isLt hd'⟩
  have hbit_le1 : bit ≤ 1 := by rw [hbit_mem]; cases x ⟨d', hd'⟩ <;> decide
  obtain ⟨hoff_prev_bound, hoff_cur_bound, hoff_dst_bound, hM_pos⟩ :=
    pascalLayer_offsets_le hd' hqk
  have hu_len : ∀ r ≤ a.k, u.mem (a.lenBase + r) = d'.choose r := fun r hr => by
    rw [hu_frame _ (by rw [htfr]; omega) (by simp only [Set.mem_union, Set.mem_Ico]; omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hlen_inv r hr
  have hu_len_q := hu_len q (by omega)
  have hu_len_q1 := hu_len (q + 1) (by omega)
  have hu_src : ∀ r ≤ a.k, ∀ i (hi : i < d'.choose r),
      u.mem (a.srcBase + (layerOffset d' r + i)) =
        (monomialLayer d' xPref r)[i]'(by rw [length_monomialLayer]; exact hi) :=
          fun r hr i hi => by
    have hr_b := layerOffset_le_monomialCount (k := a.k) hd'.le (show r + 1 ≤ a.k + 1 by omega)
    rw [layerOffset_succ] at hr_b
    rw [hu_frame _ (by rw [htfr]; omega) (by simp only [Set.mem_union, Set.mem_Ico]; omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hsrc_inv r hr i hi
  let c1 : CopyScaleArgs := ⟨a.srcBase + (layerOffset d' q + d'.choose q),
    a.dstBase + layerOffset (d' + 1) (q + 1), 1, d'.choose (q + 1)⟩
  obtain ⟨hc1_s, hc1_tr⟩ := copyScaleSliceProg_spec c1 1 u
    (Or.inl (by dsimp only [c1, M] at *; omega)) (by dsimp only [c1, M] at *; rw [hufr]; omega)
    (by dsimp only [c1, M] at *; rw [hufr]; omega)
    (fun i hi => by
      dsimp only [c1] at hi ⊢
      rw [Nat.add_assoc, ← layerOffset_succ, hu_src (q + 1) (by omega) i hi]
      exact mem_monomialLayer_le_one d' xPref (q + 1) (List.getElem_mem _))
    (hfit.of_le (by dsimp only [c1]; rw [hufr]; omega))
  obtain ⟨_, _, hmod_c1, hc1_fr, hc1_mem⟩ := framedTriple_iff_realization.mp hc1_tr
  generalize hu1_def : (Memory.spec 0).clientState u (copyScaleSliceProg c1) = u1
    at hmod_c1 hc1_fr hc1_mem
  let c2 : CopyScaleArgs := ⟨a.srcBase + layerOffset d' q,
    a.dstBase + layerOffset (d' + 1) (q + 1) + d'.choose (q + 1), bit, d'.choose q⟩
  obtain ⟨hc2_s, hc2_tr⟩ := copyScaleSliceProg_spec c2 1 u1
    (Or.inl (by dsimp only [c2]; omega)) (by dsimp only [c2]; rw [hc1_fr, hufr]; omega)
    (by dsimp only [c2]; rw [hc1_fr, hufr]; omega)
    (fun i hi => by
      dsimp only [c2] at hi ⊢
      rw [Nat.add_assoc, hmod_c1.2 _ (by omega) (by dsimp only [c1]; simp; omega),
        hu_src q (by omega) i hi]
      exact mem_monomialLayer_le_one d' xPref q (List.getElem_mem _))
    (hfit.of_le (by dsimp only [c2]; rw [hc1_fr, hufr]; omega))
  have hsub_c1 : Set.Ico c1.dst (c1.dst + c1.len) ⊆ S_inner :=
    Set.subset_union_of_subset_left (Set.Ico_subset_Ico (by dsimp only [c1]; omega)
      (by dsimp only [c1, M]; omega)) _
  have hsub_c2 : Set.Ico c2.dst (c2.dst + c2.len) ⊆ S_inner :=
    Set.subset_union_of_subset_left (Set.Ico_subset_Ico (by dsimp only [c2]; omega)
      (by dsimp only [c2, M]; omega)) _
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [lst]; omega),
    hfit.of_le (by dsimp only [env, lst]; omega),
    hfit.of_le (by dsimp only [env, lst]; rw [hu_len_q]; omega),
    hfit.of_le (by dsimp only [env, lst]; rw [hu_len_q1]; omega),
    hfit.of_le (by dsimp only [env, lst]; omega),
    hfit.of_le (by dsimp only [lst]; rw [hu_len_q1, hu_len_q]; omega),
    by dsimp only [env, lst]; rw [hu_len_q, hu_len_q1]; exact hc1_s,
    by dsimp only [env, lst]; rw [hu_len_q, hu_len_q1, hu1_def]; exact hc2_s⟩, ?_⟩
  unfold pascalLayerStep; dsimp only [env, lst]
  refine (Memory.FramedTriple.read_bind (by rw [hufr]; omega) (c := 4 * M + 2)
    (Memory.FramedTriple.read_bind (by rw [hufr]; omega) (c := 4 * M + 1) ?_)).mono
    (by omega) fun _ _ => id
  rw [hu_len_q, hu_len_q1]
  refine (Memory.FramedTriple.seq (c₂ := 2 * c2.len + 1) hc1_tr hsub_c1 ?_).mono
    (by dsimp only [c1, c2]; omega) fun _ _ => id
  rw [hu1_def]
  refine (Memory.FramedTriple.call hc2_tr hsub_c2 fun _ u2 ⟨hu2_fr, hu2_mem⟩ hmod_c2 =>
    Memory.FramedTriple.write_bind_of_mem (k := fun _ =>
      pure (⟨q + 1, layerOffset d' q + d'.choose q,
      layerOffset (d' + 1) (q + 1) + d'.choose (q + 1) + d'.choose q⟩ : PascalLayerState))
      (by rw [hu2_fr, hc1_fr, hufr]; omega) (hfit.of_le (by omega))
      (show a.nextLenBase + (q + 1) ∈ S_inner from Or.inr ⟨by omega, by omega⟩)
      (Memory.FramedTriple.pure (c := 0) ?_)).mono (by dsimp only [c2]; omega) fun _ _ => id
  refine ⟨hu2_fr.trans (hc1_fr.trans hufr), rfl, (layerOffset_succ d' q).symm, by
      dsimp only
      have hcs : (d' + 1).choose (q + 1) = d'.choose q + d'.choose (q + 1) :=
        Nat.choose_succ_succ d' q
      rw [layerOffset_succ (d' + 1) (q + 1), hcs]; omega,
    fun r hr => ?_, fun r hr i hi => ?_⟩
  · dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hr) with hlt | rfl
    · rw [Function.update_of_ne (by omega), hmod_c2.2 _ (by rw [hc1_fr, hufr]; omega)
        (by dsimp only [c2, M] at *; simp only [Set.mem_Ico]; omega),
        hmod_c1.2 _ (by rw [hufr]; omega)
        (by dsimp only [c1, M] at *; simp only [Set.mem_Ico]; omega)]
      exact hnlen_done r (by omega)
    · rw [Function.update_self, Nat.choose_succ_succ]; exact Nat.add_comm _ _
  · exact pascalLayer_dst_post a x u u1 u2 hd' hqk hl1 hl2 hl3 (by rw [hufr]; exact hfr)
      hc1_fr hbit_mem hu_src hdst_done c1 c2 rfl rfl hmod_c1 hc1_mem hmod_c2 hu2_mem r hr i hi

private theorem pascalCoord_inner_loop_spec {w d' : ℕ} (a : MonomialVecArgs) (x : Fin a.d → Bool)
    (s t : Memory.State) (hd' : d' < a.d)
    (hl1 : a.srcBase + monomialCount a.d a.k ≤ a.dstBase)
    (hl2 : a.dstBase + monomialCount a.d a.k ≤ a.lenBase)
    (hl3 : a.lenBase + (a.k + 1) ≤ a.nextLenBase) (hfr : a.nextLenBase + (a.k + 1) ≤ s.frontier)
    (hfit : Fits w (s.frontier + 2 * monomialCount a.d a.k + a.d + a.k + 16))
    (htfr : t.frontier = s.frontier) (hbit_mem : t.mem (a.vecBase + d') = (x ⟨d', hd'⟩).toNat)
    (hlen_inv : ∀ q ≤ a.k, t.mem (a.lenBase + q) = d'.choose q)
    (hsrc_inv : ∀ q ≤ a.k, ∀ i (hi : i < d'.choose q),
      t.mem (a.srcBase + (layerOffset d' q + i)) =
        (monomialLayer d' (fun j : Fin d' => x ⟨j.val, lt_trans j.isLt hd'⟩) q)[i]'(by
          rw [length_monomialLayer]; exact hi)) :
    let M := monomialCount a.d a.k
    let t1 : Memory.State :=
      ⟨Function.update (Function.update t.mem a.dstBase 1) a.nextLenBase 1, t.frontier⟩
    let env : PascalLayerEnv := ⟨a.srcBase, a.dstBase, a.lenBase, a.nextLenBase,
      t.mem (a.vecBase + d')⟩
    let S_inner : Set ℕ :=
      Set.Ico a.dstBase (a.dstBase + M) ∪ Set.Ico a.nextLenBase (a.nextLenBase + (a.k + 1))
    iterationSafe pascalLayerStep PascalLayerStepSafe w env a.k ⟨0, 0, 1⟩ t1 ∧
    Memory.FramedTriple w t1 (iterate pascalLayerStep env a.k ⟨0, 0, 1⟩)
      ((4 * M + 3) * a.k) S_inner fun lst u =>
      u.frontier = s.frontier ∧ lst.dstOff = layerOffset (d' + 1) (a.k + 1) ∧
      (∀ r ≤ a.k, u.mem (a.nextLenBase + r) = (d' + 1).choose r) ∧
      (∀ r ≤ a.k, ∀ i (hi : i < (d' + 1).choose r),
        u.mem (a.dstBase + (layerOffset (d' + 1) r + i)) =
          (monomialLayer (d' + 1) (fun j : Fin (d' + 1) =>
            x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩) r)[i]'(by
            rw [length_monomialLayer]; exact hi)) := by
  intro M t1 env S_inner
  let xNext : Fin (d' + 1) → Bool := fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩
  exact Memory.FramedTriple.iterate (body := pascalLayerStep)
    (safe := PascalLayerStepSafe) (w := w) (d := env) (c := 4 * M + 3) (n := a.k)
    (a₀ := ⟨0, 0, 1⟩) (s := t1) (S := S_inner)
    (Q := fun lst u => u.frontier = s.frontier ∧ lst.dstOff = layerOffset (d' + 1) (a.k + 1) ∧
      (∀ r ≤ a.k, u.mem (a.nextLenBase + r) = (d' + 1).choose r) ∧
      (∀ r ≤ a.k, ∀ i (hi : i < (d' + 1).choose r),
        u.mem (a.dstBase + (layerOffset (d' + 1) r + i)) =
        (monomialLayer (d' + 1) xNext r)[i]'(by rw [length_monomialLayer]; exact hi)))
    (fun q lst u => u.frontier = s.frontier ∧ lst.q = q ∧ lst.prevOff = layerOffset d' q ∧
      lst.dstOff = layerOffset (d' + 1) (q + 1) ∧
      (∀ r ≤ q, u.mem (a.nextLenBase + r) = (d' + 1).choose r) ∧
      (∀ r ≤ q, ∀ i (hi : i < (d' + 1).choose r), u.mem (a.dstBase + (layerOffset (d' + 1) r + i)) =
        (monomialLayer (d' + 1) xNext r)[i]'(by rw [length_monomialLayer]; exact hi)))
    ⟨htfr, rfl, by simp [layerOffset], by simp [layerOffset],
      fun r hr => by
        have hr0 : r = 0 := by omega
        subst hr0
        simp only [t1, Nat.add_zero, Function.update_self, Nat.choose_zero_right],
      fun r hr i hi => by
        have hr0 : r = 0 := by omega
        subst hr0
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [layerOffset_zero, zero_add, Nat.add_zero, monomialLayer, List.getElem_cons_zero]
        change Function.update (Function.update t.mem a.dstBase 1) a.nextLenBase 1 a.dstBase = 1
        rw [Function.update_of_ne (by omega), Function.update_self]⟩
    (fun q hqk lst u ⟨hufr, hq_eq, hpoff, hdoff, hnlen_done, hdst_done⟩ ⟨_, hu_frame⟩ => by
      obtain ⟨q0, p0, d0⟩ := lst
      dsimp only at hq_eq hpoff hdoff
      subst q0 p0 d0
      exact pascalLayerStep_body_spec a x s t u hd' hqk (t.mem (a.vecBase + d')) hl1 hl2 hl3 hfr
        hfit hbit_mem hlen_inv hsrc_inv htfr hufr hu_frame hnlen_done hdst_done)
    (fun lst u ⟨hufr, _, _, hdoff, hnlen, hdst⟩ _ => ⟨hufr, hdoff, hnlen, hdst⟩)

private theorem pascalCoordStep_body_spec {w d' : ℕ} (a : MonomialVecArgs) (x : Fin a.d → Bool)
    (s t : Memory.State) (hd' : d' < a.d)
    (hvec : a.vecBase + a.d ≤ a.srcBase) (hl1 : a.srcBase + monomialCount a.d a.k ≤ a.dstBase)
    (hl2 : a.dstBase + monomialCount a.d a.k ≤ a.lenBase)
    (hl3 : a.lenBase + (a.k + 1) ≤ a.nextLenBase) (hfr : a.nextLenBase + (a.k + 1) ≤ s.frontier)
    (hfit : Fits w (s.frontier + 2 * monomialCount a.d a.k + a.d + a.k + 16))
    (htfr : t.frontier = s.frontier) (hbit_mem : t.mem (a.vecBase + d') = (x ⟨d', hd'⟩).toNat)
    (hlen_inv : ∀ q ≤ a.k, t.mem (a.lenBase + q) = d'.choose q)
    (hsrc_inv : ∀ q ≤ a.k, ∀ i (hi : i < d'.choose q),
      t.mem (a.srcBase + (layerOffset d' q + i)) =
        (monomialLayer d' (fun j : Fin d' => x ⟨j.val, lt_trans j.isLt hd'⟩) q)[i]'(by
          rw [length_monomialLayer]; exact hi)) :
    let M := monomialCount a.d a.k
    let S : Set ℕ := Set.Ico a.srcBase (a.nextLenBase + (a.k + 1))
    PascalCoordStepSafe w (a, (d', monomialCount d' a.k)) t ∧
    Memory.FramedTriple w t (pascalCoordStep (a, (d', monomialCount d' a.k)))
      ((4 * a.k + 2) * M + 5 * a.k + 6) S fun st' t' =>
      t'.frontier = s.frontier ∧ Prod.fst st' = d' + 1 ∧ Prod.snd st' = monomialCount (d' + 1) a.k ∧
      (∀ q ≤ a.k, t'.mem (a.lenBase + q) = (d' + 1).choose q) ∧
      (∀ q ≤ a.k, ∀ i (hi : i < (d' + 1).choose q),
        t'.mem (a.srcBase + (layerOffset (d' + 1) q + i)) =
          (monomialLayer (d' + 1) (fun j : Fin (d' + 1) =>
            x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩) q)[i]'(by
            rw [length_monomialLayer]; exact hi)) := by
  intro M S
  have hM_pos : 1 ≤ M := by
    dsimp only [M, monomialCount]; rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos a.k)]
    simp only [Nat.choose_zero_right]; omega
  let xNext : Fin (d' + 1) → Bool := fun j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd'⟩
  set bit := t.mem (a.vecBase + d')
  let t1 : Memory.State :=
    ⟨Function.update (Function.update t.mem a.dstBase 1) a.nextLenBase 1, t.frontier⟩
  let env : PascalLayerEnv := ⟨a.srcBase, a.dstBase, a.lenBase, a.nextLenBase, bit⟩
  let S_inner : Set ℕ :=
    Set.Ico a.dstBase (a.dstBase + M) ∪ Set.Ico a.nextLenBase (a.nextLenBase + (a.k + 1))
  have hsub_inner : S_inner ⊆ S :=
    Set.union_subset (Set.Ico_subset_Ico (by omega) (by omega))
      (Set.Ico_subset_Ico (by omega) le_rfl)
  obtain ⟨hinner_s, hinner_tr⟩ :=
    pascalCoord_inner_loop_spec a x s t hd' hl1 hl2 hl3 hfr hfit htfr hbit_mem hlen_inv hsrc_inv
  obtain ⟨_, _, hmod_in, hu_fr, hdoff_end, hu_nlen, hu_dst⟩ :=
    framedTriple_iff_realization.mp hinner_tr
  generalize hlst_def : (Memory.spec 0).clientResult t1
    (iterate pascalLayerStep env a.k ⟨0, 0, 1⟩) = lst at hdoff_end
  generalize hu_def : (Memory.spec 0).clientState t1
    (iterate pascalLayerStep env a.k ⟨0, 0, 1⟩) = u at hmod_in hu_fr hu_nlen hu_dst
  have hdoff_le_M : lst.dstOff ≤ M := hdoff_end ▸ layerOffset_le_monomialCount (k := a.k) hd' le_rfl
  let cLen : CopyScaleArgs := ⟨a.nextLenBase, a.lenBase, 1, a.k + 1⟩
  obtain ⟨hcl_s, hcl_tr⟩ := copyScaleSliceProg_spec cLen M u
    (Or.inr (by dsimp only [cLen]; omega)) (by dsimp only [cLen]; rw [hu_fr]; omega)
    (by dsimp only [cLen]; rw [hu_fr]; omega)
    (fun q hq => by
      dsimp only [cLen] at hq ⊢; rw [hu_nlen q (by omega)]
      have h1 := layerOffset_le_monomialCount (k := a.k) (by omega : d' + 1 ≤ a.d)
        (show q + 1 ≤ a.k + 1 by omega)
      rw [layerOffset_succ] at h1; omega)
    (hfit.of_le (by dsimp only [cLen]; rw [hu_fr]; omega))
  obtain ⟨_, _, hmod_cl, hu'_fr, hu'_len⟩ := framedTriple_iff_realization.mp hcl_tr
  generalize hu'_def : (Memory.spec 0).clientState u (copyScaleSliceProg cLen) = u'
    at hmod_cl hu'_fr hu'_len
  let cVec : CopyScaleArgs := ⟨a.dstBase, a.srcBase, 1, lst.dstOff⟩
  obtain ⟨hcv_s, hcv_tr⟩ := copyScaleSliceProg_spec cVec 1 u'
    (Or.inr (by dsimp only [cVec]; omega)) (by dsimp only [cVec]; rw [hu'_fr, hu_fr]; omega)
    (by dsimp only [cVec]; rw [hu'_fr, hu_fr]; omega)
    (fun idx hidx => by
      dsimp only [cVec] at hidx ⊢; rw [hdoff_end] at hidx
      obtain ⟨r, hr, i, hi, rfl⟩ := exists_layer_decomp hidx
      rw [hmod_cl.2 _ (by rw [hu_fr]; omega) (by dsimp only [cLen]; simp; omega),
        hu_dst r (by omega) i hi]
      exact mem_monomialLayer_le_one (d' + 1) xNext r (List.getElem_mem _))
    (hfit.of_le (by dsimp only [cVec]; rw [hu'_fr, hu_fr]; omega))
  have hsub_cl : Set.Ico cLen.dst (cLen.dst + cLen.len) ⊆ S :=
    Set.Ico_subset_Ico (by dsimp only [cLen]; omega) (by dsimp only [cLen]; omega)
  have hsub_cv : Set.Ico cVec.dst (cVec.dst + cVec.len) ⊆ S :=
    Set.Ico_subset_Ico (by dsimp only [cVec]; omega) (by dsimp only [cVec]; omega)
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
    hfit.of_le (by dsimp only; omega),
    hfit.of_le (by dsimp only; omega), hinner_s, by dsimp only; rw [hu_def]; exact hcl_s,
    by dsimp only; rw [hlst_def, hu_def, hu'_def]; exact hcv_s⟩, ?_⟩
  unfold pascalCoordStep; dsimp only
  refine (Memory.FramedTriple.read_bind (by rw [htfr]; omega) (c := (4 * a.k + 2) * M + 5 * a.k + 5)
    (Memory.FramedTriple.write_bind_of_mem (k := fun _ => do
        Memory.write a.nextLenBase 1
        let st ← iterate pascalLayerStep env a.k ⟨0, 0, 1⟩
        copyScaleSliceProg cLen
        copyScaleSliceProg ⟨a.dstBase, a.srcBase, 1, st.dstOff⟩
        pure (d' + 1, st.dstOff))
      (by rw [htfr]; omega) (hfit.of_le (by omega)) (show a.dstBase ∈ S from ⟨by omega, by omega⟩)
      (Memory.FramedTriple.write_bind_of_mem (k := fun _ => do
          let st ← iterate pascalLayerStep env a.k ⟨0, 0, 1⟩
          copyScaleSliceProg cLen
          copyScaleSliceProg ⟨a.dstBase, a.srcBase, 1, st.dstOff⟩
          pure (d' + 1, st.dstOff))
        (by rw [htfr]; omega) (hfit.of_le (by omega))
        (show a.nextLenBase ∈ S from ⟨by omega, by omega⟩)
        ((Memory.FramedTriple.seq (c₂ := 2 * cLen.len + (2 * cVec.len + 0))
          hinner_tr hsub_inner ?_).mono ?_ fun _ _ => id)))).mono (by omega) fun _ _ => id
  · rw [hlst_def, hu_def]
    refine Memory.FramedTriple.seq (c₂ := 2 * cVec.len + 0) hcl_tr hsub_cl ?_
    rw [hu'_def]
    refine Memory.FramedTriple.call hcv_tr hsub_cv fun _ u'' ⟨hu''_fr, hu''_vec⟩ hmod_cv =>
      Memory.FramedTriple.pure (c := 0) ⟨hu''_fr.trans (hu'_fr.trans hu_fr), rfl, hdoff_end,
        fun q hq => ?_, fun q hq i hi => ?_⟩
    · rw [hmod_cv.2 _ (by rw [hu'_fr, hu_fr]; omega) (by dsimp only [cVec]; simp; omega)]
      have hcl_q := hu'_len q (by dsimp only [cLen]; omega)
      dsimp only [cLen] at hcl_q; rw [hcl_q, one_mul]; exact hu_nlen q hq
    · have hidx_lt : layerOffset (d' + 1) q + i < lst.dstOff := by
        rw [hdoff_end]
        have h1 : layerOffset (d' + 1) (q + 1) ≤ layerOffset (d' + 1) (a.k + 1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [layerOffset_succ] at h1; omega
      have hcv_i := hu''_vec (layerOffset (d' + 1) q + i) hidx_lt
      dsimp only [cVec] at hcv_i
      rw [hcv_i, one_mul, hmod_cl.2 _ (by rw [hu_fr]; omega) (by dsimp only [cLen]; simp; omega)]
      exact hu_dst q hq i hi
  · have h1 : (4 * M + 3) * a.k = 4 * (a.k * M) + 3 * a.k := by ring
    have h2 : (4 * a.k + 2) * M = 4 * (a.k * M) + 2 * M := by ring
    have hcl_l : cLen.len = a.k + 1 := rfl
    have hcv_l : cVec.len = lst.dstOff := rfl
    dsimp only [M] at h1 h2 hdoff_le_M ⊢
    rw [hcl_l, hcv_l]; omega
private theorem monomialVec_init_inv (a : MonomialVecArgs) (x : Fin a.d → Bool)
    (s1 : Memory.State) (hl1 : a.srcBase + monomialCount a.d a.k ≤ a.dstBase)
    (hl2 : a.dstBase + monomialCount a.d a.k ≤ a.lenBase)
    (hM_pos : 1 ≤ monomialCount a.d a.k)
    (hzf_zero : ∀ q < a.k + 1, s1.mem (a.lenBase + q) = 0) :
    let s2 : Memory.State :=
      ⟨Function.update (Function.update s1.mem a.lenBase 1) a.srcBase 1, s1.frontier⟩
    1 = monomialCount 0 a.k ∧
    (∀ q ≤ a.k, s2.mem (a.lenBase + q) = (0 : ℕ).choose q) ∧
    (∀ q ≤ a.k, ∀ i (hi : i < (0 : ℕ).choose q),
      s2.mem (a.srcBase + (layerOffset 0 q + i)) =
        (monomialLayer 0 (fun j : Fin 0 => x ⟨j.val, lt_of_lt_of_le j.isLt (Nat.zero_le _)⟩)
          q)[i]'(by rw [length_monomialLayer]; exact hi)) := by
  refine ⟨?_, fun q hq => ?_, fun q _ i hi => ?_⟩
  · dsimp only [monomialCount]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos a.k)]
    simp only [Nat.choose_zero_right]
    have h0 : ∑ q ∈ Finset.Ico 1 (a.k + 1), Nat.choose 0 q = 0 :=
      Finset.sum_eq_zero fun q hq => by
        have := (Finset.mem_Ico.mp hq).1; cases q <;> [omega; rfl]
    rw [h0]
  · change Function.update (Function.update s1.mem a.lenBase 1) a.srcBase 1 (a.lenBase + q) = _
    rw [Function.update_of_ne (by omega)]
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp
    · rw [Function.update_of_ne (by omega), hzf_zero q (by omega)]
      cases q <;> [omega; rfl]
  · cases q with
    | zero =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [layerOffset_zero, zero_add, Nat.add_zero, monomialLayer, List.getElem_cons_zero]
      change Function.update _ a.srcBase 1 a.srcBase = 1
      exact Function.update_self ..
    | succ q => simp at hi

/-- Exact specification for `monomialVecProg`. -/
theorem monomialVecProg_spec {w : ℕ} (a : MonomialVecArgs) (x : Fin a.d → Bool) (s : Memory.State)
  (hvec : a.vecBase + a.d ≤ a.srcBase) (hl1 : a.srcBase + monomialCount a.d a.k ≤ a.dstBase) (hl2 :
  a.dstBase + monomialCount a.d a.k ≤ a.lenBase) (hl3 : a.lenBase + (a.k + 1) ≤ a.nextLenBase) (hfr
  : a.nextLenBase + (a.k + 1) ≤ s.frontier) (hx : ∀ j : Fin a.d, s.mem (a.vecBase + j.val) = (x
  j).toNat) (hfit : Fits w (s.frontier + 2 * monomialCount a.d a.k + a.d + a.k + 16)) :
    let M := monomialCount a.d a.k
    MonomialVecSafe w a s ∧
    Memory.FramedTriple w s (monomialVecProg a) ((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 8))
      (Set.Ico a.srcBase (a.nextLenBase + (a.k + 1))) fun res t => t.frontier = s.frontier ∧ res = M
      ∧
        (∀ q ≤ a.k, t.mem (a.lenBase + q) = a.d.choose q) ∧ (∀ idx (hidx : idx < M),
          t.mem (a.srcBase + idx) =
            (monomialVec a.d a.k x)[idx]'(by rw [length_monomialVec]; exact hidx)) := by
  intro M
  let S : Set ℕ := Set.Ico a.srcBase (a.nextLenBase + (a.k + 1))
  have hM_pos : 1 ≤ M := by
    dsimp only [M, monomialCount]; rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos a.k)]
    simp only [Nat.choose_zero_right]; omega
  obtain ⟨hzf_s, hzf_tr⟩ :=
    zeroFillProg_spec a.lenBase (a.k + 1) s (by omega) (hfit.of_le (by omega))
  obtain ⟨_, _, hmod_zf, hzf_fr, hzf_zero⟩ := framedTriple_iff_realization.mp hzf_tr
  generalize hs1_def : (Memory.spec 0).clientState s (zeroFillProg (a.lenBase, a.k + 1)) = s1
    at hmod_zf hzf_fr hzf_zero
  let s2 : Memory.State :=
    ⟨Function.update (Function.update s1.mem a.lenBase 1) a.srcBase 1, s1.frontier⟩
  have hs2_vec : ∀ j : Fin a.d, s2.mem (a.vecBase + j.val) = (x j).toNat := fun j => by
    have hj_lt := j.isLt
    change Function.update (Function.update s1.mem a.lenBase 1) a.srcBase 1 _ = _
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      hmod_zf.2 _ (by omega) (by simp; omega)]
    exact hx j
  obtain ⟨hm0, hinit_len, hinit_src⟩ := monomialVec_init_inv a x s1 hl1 hl2 hM_pos hzf_zero
  have hcoord_loop := Memory.FramedTriple.iterate (body := pascalCoordStep)
    (safe := PascalCoordStepSafe) (w := w) (d := a) (c := (4 * a.k + 2) * M + 5 * a.k + 6)
    (n := a.d) (a₀ := (0, 1)) (s := s2) (S := S)
    (Q := fun res t => t.frontier = s.frontier ∧ Prod.snd res = M ∧
      (∀ q ≤ a.k, t.mem (a.lenBase + q) = a.d.choose q) ∧ (∀ q ≤ a.k, ∀ i (hi : i < a.d.choose q),
        t.mem (a.srcBase + (layerOffset a.d q + i)) =
          (monomialLayer a.d x q)[i]'(by rw [length_monomialLayer]; exact hi)))
    (fun d' st t => t.frontier = s.frontier ∧ Prod.fst st = d' ∧
      Prod.snd st = monomialCount d' a.k ∧ (∀ hd' : d' ≤ a.d,
        (∀ q ≤ a.k, t.mem (a.lenBase + q) = d'.choose q) ∧ (∀ q ≤ a.k, ∀ i (hi : i < d'.choose q),
          t.mem (a.srcBase + (layerOffset d' q + i)) =
            (monomialLayer d' (fun j : Fin d' => x ⟨j.val, lt_of_lt_of_le j.isLt hd'⟩) q)[i]'(by
              rw [length_monomialLayer]; exact hi))))
    ⟨hzf_fr, rfl, hm0, fun _ => ⟨hinit_len, hinit_src⟩⟩
    (fun d' hd' st t ⟨htfr, hfd, hsd, hinv_all⟩ ⟨_, hframe⟩ => by
      obtain ⟨d0, m0⟩ := st; dsimp only at hfd hsd; subst d0 m0
      obtain ⟨hlen_inv, hsrc_inv⟩ := hinv_all hd'.le
      have hbit_mem : t.mem (a.vecBase + d') = (x ⟨d', hd'⟩).toNat := by
        rw [hframe _ (by dsimp only [s2]; rw [hzf_fr]; omega) (by simp [S]; omega)]
        exact hs2_vec ⟨d', hd'⟩
      obtain ⟨hs_step, htr_step⟩ := pascalCoordStep_body_spec a x s t hd' hvec hl1 hl2 hl3 hfr
        hfit htfr hbit_mem hlen_inv hsrc_inv
      exact ⟨hs_step, htr_step.mono le_rfl fun _ _ ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, fun _ => ⟨h4, h5⟩⟩⟩)
    (fun res t ⟨htfr, _, htot, hinv_all⟩ _ => by
      obtain ⟨hlen_f, hsrc_f⟩ := hinv_all le_rfl
      exact ⟨htfr, htot, hlen_f, fun q hq i hi => by simpa only [Fin.eta] using hsrc_f q hq i hi⟩)
  obtain ⟨hcoord_s, hcoord_tr⟩ := hcoord_loop
  have hsub_zf : Set.Ico a.lenBase (a.lenBase + (a.k + 1)) ⊆ S :=
    Set.Ico_subset_Ico (by omega) (by omega)
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega), hzf_s, by rw [hs1_def]; exact hcoord_s⟩,
    ?_⟩
  unfold monomialVecProg
  have hcost_tot : a.k + 1 + ((((4 * a.k + 2) * M + 5 * a.k + 6) * a.d + 0) + 1 + 1) ≤
      (a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 8) := by
    have hmul : (a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 8) =
        ((4 * a.k + 2) * M + 5 * a.k + 8) * a.d + ((4 * a.k + 2) * M + 5 * a.k + 8) := by ring
    have hmono := Nat.mul_le_mul_right a.d (show (4 * a.k + 2) * M + 5 * a.k + 6 ≤
      (4 * a.k + 2) * M + 5 * a.k + 8 by omega)
    omega
  refine (Memory.FramedTriple.seq (c₂ := (((4 * a.k + 2) * M + 5 * a.k + 6) * a.d + 0) + 1 + 1)
    hzf_tr hsub_zf ?_).mono hcost_tot fun _ _ => id
  rw [hs1_def]
  refine Memory.FramedTriple.write_bind_of_mem
    (k := fun _ => do
      Memory.write a.srcBase 1
      let res ← iterate pascalCoordStep a a.d (0, 1)
      pure (Prod.snd res))
    (by rw [hzf_fr]; omega) (hfit.of_le (by omega)) (show a.lenBase ∈ S from ⟨by omega, by omega⟩)
    (Memory.FramedTriple.write_bind_of_mem
      (k := fun _ => do let res ← iterate pascalCoordStep a a.d (0, 1); pure (Prod.snd res))
      (by rw [hzf_fr]; omega) (hfit.of_le (by omega)) (show a.srcBase ∈ S from ⟨by omega, by omega⟩)
      (Memory.FramedTriple.call hcoord_tr subset_rfl
        fun res t ⟨htfr, htot, hlen_f, hsrc_f⟩ _ =>
          Memory.FramedTriple.pure (c := 0) ⟨htfr, htot, hlen_f, fun idx hidx => ?_⟩))
  obtain ⟨q, hq, i, hi, rfl⟩ := exists_layer_decomp (M := a.k + 1) hidx
  exact (hsrc_f q (by omega) i hi).trans
    (getElem_flatten_layers (monomialLayer a.d x) (length_monomialLayer a.d x) hq hi).symm
private structure AghpBitsArgs where (m d pow2m modPoly x y bitBase : ℕ)
private word_enc_structure encAghpBitsArgs : AghpBitsArgs where
  m : wordWords, d : wordWords, pow2m : wordWords, modPoly : wordWords,
  x : wordWords, y : wordWords, bitBase : wordWords
private instance : WordEncoding AghpBitsArgs := ⟨7, encAghpBitsArgs⟩
private def aghpBitsStep (p : AghpBitsArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let a := Prod.fst p
  let j := Prod.fst (Prod.snd p)
  let powX := Prod.snd (Prod.snd p)
  do
    let dot ← gfDotBitProg (a.m, (powX, a.y))
    Memory.write (a.bitBase + j) dot
    let powX' ← gfMulWordProg (⟨a.m, a.pow2m, a.modPoly, a.x⟩, powX)
    pure (j + 1, powX')
private def AghpBitsStepSafe (w : ℕ) (p : AghpBitsArgs × (ℕ × ℕ)) (s : Memory.State) : Prop := let a
  := (Prod.fst p)
  let j := (Prod.fst (Prod.snd p))
  let powX := (Prod.snd (Prod.snd p))
  let dot :=
  (gfDotBit a.m powX a.y); let s1 : Memory.State := (⟨Function.update s.mem (a.bitBase + j) dot,
  s.frontier⟩)
  Fits w 1 ∧ Fits w (a.bitBase + j) ∧ Fits w (j + 1) ∧ GfDotBitSafe w (a.m, (powX,
  a.y)) s ∧ GfMulWordSafe w (⟨a.m, a.pow2m, a.modPoly, a.x⟩, powX) s1 ∧ (Memory.spec 0).clientResult
  s (gfDotBitProg (a.m, (powX, a.y))) = dot ∧ (Memory.spec 0).clientState s (gfDotBitProg (a.m,
  (powX, a.y))) = s
private theorem aghpBitsStep_realizes : Realizes .exact aghpBitsStep WordEncoding.encode
  WordEncoding.encode AghpBitsStepSafe (fun p _ => 2 * (Prod.fst p).m + 4) := by
  unfold aghpBitsStep; realize [gfDotBitProg_realizes, gfMulWordProg_realizes]; all_goals
    rcases d with ⟨a, ⟨j, powX⟩⟩
    rcases h with ⟨h1, hb, hj1, hdot, hmul, hr, hs⟩
    dsimp only at *
    simp only [hr, hs] at *
    omega
private def fillAghpBitsProg (a : AghpBitsArgs) : Memory.Prog Unit := do
  let _ ← iterate aghpBitsStep a a.d (0, 1)
  pure ()
private def FillAghpBitsSafe (w : ℕ) (a : AghpBitsArgs) (s : Memory.State) : Prop := Fits w 1 ∧
  iterationSafe aghpBitsStep AghpBitsStepSafe w a a.d (0, 1) s
private theorem fillAghpBitsProg_realizes : Realizes .exact fillAghpBitsProg WordEncoding.encode
  WordEncoding.encode FillAghpBitsSafe (fun a _ => a.d * (2 * a.m + 5)) := by
  unfold fillAghpBitsProg
  realize [aghpBitsStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · exact iterationWork_fst aghpBitsStep (fun a => 2 * a.m + 4) d d.d (0, 1) s ▸ le_rfl
private theorem fillAghpBitsProg_spec {w : ℕ} (tParam : ℕ) (a : AghpBitsArgs) (s : Memory.State) (hm
  : a.m = 2 * 3 ^ tParam) (hp2 : a.pow2m = 2 ^ a.m) (hpoly : a.modPoly = 2 ^ a.m + 2 ^ (a.m / 2) +
  1) (hfr : a.bitBase + a.d ≤ s.frontier) (hfit : Fits w (4 * 2 ^ a.m + s.frontier + a.d + a.m +
  16)) : FillAghpBitsSafe w a s ∧ Memory.FramedTriple w s (fillAghpBitsProg a) a.d (Set.Ico
  a.bitBase (a.bitBase + a.d)) fun _ t => t.frontier = s.frontier ∧ ∀ j : Fin a.d, t.mem (a.bitBase
  + j.val) = (aghpVec tParam a.d a.x a.y j).toNat := by
  let S : Set ℕ := Set.Ico a.bitBase (a.bitBase + a.d)
  have hm2 : 2 ≤ a.m :=
   (by have : 1 ≤ 3 ^ tParam := Nat.one_le_pow tParam 3 (by decide); omega)
  have h1lt2m : 1 < 2 ^
   a.m := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hloop := Memory.FramedTriple.iterate (body := aghpBitsStep) (safe := AghpBitsStepSafe)
    (w := w) (d := a) (c := 1) (n := a.d) (a₀ := (0, 1)) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      ∀ j : Fin a.d, t.mem (a.bitBase + j.val) = (aghpVec tParam a.d a.x a.y j).toNat)
    (fun k st t => t.frontier = s.frontier ∧ Prod.fst st = k ∧
      Prod.snd st < 2 ^ a.m ∧ Prod.snd st = Nat.iterate (gfMulWord a.m · a.x) k 1 ∧
      ∀ j : Fin a.d, j.val < k → t.mem (a.bitBase + j.val) = (aghpVec tParam a.d a.x a.y j).toNat)
    ⟨rfl, rfl, h1lt2m, rfl, fun _ h => by omega⟩
    (fun k hk st t ⟨htfr, hfk, hp_lt, hp_eq, hdone⟩ _ => by
      obtain ⟨j0, powX⟩ := st
      dsimp only at hfk hp_lt hp_eq
      subst j0
      obtain ⟨hdot_s, hdot_tr⟩ := gfDotBitProg_spec a.m powX a.y t hp_lt (hfit.of_le (by omega))
      obtain ⟨_, _, _, hdot_res, hdot_st⟩ := framedTriple_iff_realization.mp hdot_tr
      let t1 : Memory.State := ⟨Function.update t.mem (a.bitBase + k) (gfDotBit a.m powX a.y),
       t.frontier⟩
      obtain ⟨hmul_s, hmul_tr⟩ := gfMulWordProg_spec ⟨a.m, a.pow2m, a.modPoly, a.x⟩ powX t1 hm2 hp2
       hpoly hp_lt (hfit.of_le (by dsimp only [t1]; omega))
      obtain ⟨_, _, _, hmul_res, hmul_lt, _⟩ := framedTriple_iff_realization.mp hmul_tr
      have
       hp_next_lt : gfMulWord a.m powX a.x < 2 ^ a.m := hmul_res ▸ hmul_lt
      have hmul_tr' :
       Memory.FramedTriple w t1 (gfMulWordProg (⟨a.m, a.pow2m, a.modPoly, a.x⟩, powX)) 0 ∅ fun r u
       => r = gfMulWord a.m powX a.x ∧ u = t1 := hmul_tr.mono le_rfl fun _ _ ⟨hr, _, hu⟩ => ⟨hr, hu⟩
      have hdot_le1 : gfDotBit a.m powX a.y ≤ 1 :=
       (by unfold gfDotBit; exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))
      refine
       ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega), hfit.of_le
       (by dsimp only; omega), hdot_s, hmul_s, hdot_res, hdot_st⟩, ?_⟩
      unfold aghpBitsStep
      dsimp
       only
      refine (Memory.FramedTriple.call_eq hdot_tr (Set.empty_subset S) (c₂ := 1)
        (Memory.FramedTriple.write_bind_of_mem
          (k := fun _ => do
            let powX' ← gfMulWordProg (⟨a.m, a.pow2m, a.modPoly, a.x⟩, powX)
            pure (k + 1, powX'))
          (by omega) (hfit.of_le (by omega)) (show a.bitBase + k ∈ S from ⟨(by omega), (by omega)⟩)
          (Memory.FramedTriple.call_eq hmul_tr' (Set.empty_subset S) (c₂ := 0)
            (Memory.FramedTriple.pure (c := 0) ?_)))).mono (by omega) fun _ _ => id
      refine ⟨htfr, rfl, hp_next_lt, ?_, fun j hj => ?_⟩
      · rw [Function.iterate_succ_apply', ← hp_eq]
      · dsimp only [t1]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · rw [Function.update_of_ne (by omega)]
          exact hdone j hlt
        · rw [heq, Function.update_self]
          unfold aghpVec
          rw [← hm, heq, ← hp_eq]
          have hmod2 :
           gfDotBit a.m powX a.y < 2 := (by unfold gfDotBit; exact Nat.mod_lt _ (by decide))
          rcases (by omega : gfDotBit a.m powX a.y = 0 ∨ gfDotBit a.m powX a.y = 1) with h0 | h1
          · rw [h0]
            rfl
          · rw [h1]
            rfl)
    (fun _ t ⟨htfr, _, _, _, hdone⟩ _ => ⟨htfr, fun j => hdone j j.isLt⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hsafe⟩, ?_⟩
  unfold fillAghpBitsProg
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0)
   h).mono (by omega) fun _ _ => id
private def addSliceStep (q : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let src := Prod.fst (Prod.fst q)
  let dst := Prod.snd (Prod.fst q)
  let i := Prod.snd q
  let u ← Memory.read (src + i)
  let v ← Memory.read (dst + i)
  Memory.write (dst + i) (v + u)
  pure (i + 1)
private abbrev AddSliceStepSafe (w : ℕ) (q : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop := let src :=
  (Prod.fst (Prod.fst q)); let dst := (Prod.snd (Prod.fst q)); let i := (Prod.snd q); Fits w (src +
  i) ∧ Fits w (dst + i) ∧ Fits w (i + 1) ∧ Fits w (s.mem (dst + i) + s.mem (src + i))
private theorem addSliceStep_realizes : Realizes .exact addSliceStep WordEncoding.encode
  WordEncoding.encode AddSliceStepSafe (fun _ _ => 0) := by
  unfold addSliceStep; realize; all_goals first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
/-- Add `len` words from `src` into disjoint `dst` in-place. -/
def addSliceProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate addSliceStep (Prod.fst d) (Prod.snd d) 0
  pure ()
/-- Realization safety for `addSliceProg`. -/
def AddSliceSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop := iterationSafe addSliceStep
  AddSliceStepSafe w (Prod.fst d) (Prod.snd d) 0 s
/-- Uniform `Realizes .exact` certificate for `addSliceProg`. -/
theorem addSliceProg_realizes : Realizes .exact addSliceProg WordEncoding.encode WordEncoding.encode
  AddSliceSafe (fun _ _ => 0) := by
    unfold addSliceProg
    realize [addSliceStep_realizes]
    exact
                                      iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
/-- Exact specification for `addSliceProg`. -/
theorem addSliceProg_spec {w : ℕ} (src dst len B : ℕ) (s : Memory.State) (hdisj : src + len ≤ dst ∨
  dst + len ≤ src) (hfrS : src + len ≤ s.frontier) (hfrD : dst + len ≤ s.frontier) (hsum : ∀ i <
  len, s.mem (dst + i) + s.mem (src + i) ≤ B) (hfit : Fits w (B + s.frontier + len + 4)) :
  AddSliceSafe w ((src, dst), len) s ∧ Memory.FramedTriple w s (addSliceProg ((src, dst), len)) (3 *
  len) (Set.Ico dst (dst + len)) fun _ t => t.frontier = s.frontier ∧ ∀ i < len, t.mem (dst + i) =
  s.mem (dst + i) + s.mem (src + i) := by
  let S : Set ℕ := Set.Ico dst (dst + len)
  have hloop := Memory.FramedTriple.iterate (body := addSliceStep) (safe := AddSliceStepSafe)
    (w := w) (d := (src, dst)) (c := 3) (n := len) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      ∀ i < len, t.mem (dst + i) = s.mem (dst + i) + s.mem (src + i))
    (fun k cur t => t.frontier = s.frontier ∧ cur = k ∧
      (∀ i < k, t.mem (dst + i) = s.mem (dst + i) + s.mem (src + i)) ∧
      (∀ i, k ≤ i → i < len → t.mem (dst + i) = s.mem (dst + i)))
    ⟨rfl, rfl, fun _ h => by omega, fun _ _ _ => rfl⟩
    (fun k hk cur t ⟨htfr, hcur, hdone, hrest⟩ ⟨_, hframe⟩ => by
      subst cur
      have hsrc_k : t.mem (src + k) = s.mem (src + k) := hframe _ (by omega)
       (by dsimp only [S]; rcases hdisj with h | h <;> simp <;> omega)
      have hdst_k : t.mem (dst +
       k) = s.mem (dst + k) := hrest k le_rfl hk
      have hb_k := hsum k hk
      refine ⟨⟨hfit.of_le
       (by dsimp only; omega), hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
       (by dsimp only; rw [hdst_k, hsrc_k]; exact hfit.of_le (by omega))⟩, ?_⟩
      unfold addSliceStep
      dsimp only
      refine (Memory.FramedTriple.read_bind (by omega) (c := 2)
       (Memory.FramedTriple.read_bind (by omega) (c := 1) ?_)).mono (by omega) fun _ _ => id
      rw
       [hsrc_k, hdst_k]
      refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k + 1))
       (by omega) (hfit.of_le (by omega)) (show dst + k ∈ S from ⟨(by omega), (by omega)⟩)
       (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
      refine ⟨htfr, rfl, fun
       i hi => ?_, fun i hki hilen => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [Function.update_of_ne (by omega)]
          exact hdone i hlt
        · rw [Function.update_self]
      · dsimp only
        rw [Function.update_of_ne (by omega)]
        exact hrest i (by omega) hilen)
    (fun _ t ⟨htfr, _, hdone, _⟩ _ => ⟨htfr, hdone⟩)
  exact ⟨hloop.1, by
    unfold addSliceProg
    exact (framedTriple_discard_unit hloop.2).mono (by omega) fun _ _ => id⟩
private structure ScaleModArgs where (base scale mod2k len : ℕ)
private word_enc_structure encScaleModArgs : ScaleModArgs where
  base : wordWords, scale : wordWords, mod2k : wordWords, len : wordWords
private instance : WordEncoding ScaleModArgs := ⟨4, encScaleModArgs⟩
private def scaleModStep (q : ScaleModArgs × ℕ) : Memory.Prog ℕ := do
  let c := Prod.fst q
  let i := Prod.snd q
  let v ← Memory.read (c.base + i)
  Memory.write (c.base + i) ((c.scale * v) % c.mod2k)
  pure (i + 1)
private abbrev ScaleModStepSafe (w : ℕ) (q : ScaleModArgs × ℕ) (s : Memory.State) : Prop := let c :=
  (Prod.fst q); let i := (Prod.snd q); 0 < c.mod2k ∧ Fits w (c.base + i) ∧ Fits w (i + 1) ∧ Fits w
  (c.scale * s.mem (c.base + i))
private theorem scaleModStep_realizes : Realizes .exact scaleModStep WordEncoding.encode
  WordEncoding.encode ScaleModStepSafe (fun _ _ => 0) := by
  unfold scaleModStep; realize; all_goals
    rcases d with ⟨c, i⟩
    rcases h with ⟨hm, hb, hi1, hmul⟩
    dsimp only at *
    first
    | fits | omega
private def scaleModSliceProg (c : ScaleModArgs) : Memory.Prog Unit := do
  let _ ← iterate scaleModStep c c.len 0
  pure ()
private def ScaleModSafe (w : ℕ) (c : ScaleModArgs) (s : Memory.State) : Prop := iterationSafe
  scaleModStep ScaleModStepSafe w c c.len 0 s
private theorem scaleModSliceProg_realizes : Realizes .exact scaleModSliceProg WordEncoding.encode
  WordEncoding.encode ScaleModSafe (fun _ _ => 0) := by
  unfold scaleModSliceProg
  realize [scaleModStep_realizes]
  exact iterationSafe_imp h (fun _ =>
   rfl) (fun _ _ hs => hs)
private theorem scaleModSliceProg_spec {w : ℕ} (c : ScaleModArgs) (B : ℕ) (s : Memory.State) (hm_pos
  : 0 < c.mod2k) (hfr : c.base + c.len ≤ s.frontier) (hB : ∀ i < c.len, s.mem (c.base + i) ≤ B)
  (hfit : Fits w (c.scale * B + c.mod2k + s.frontier + c.len + 4)) : ScaleModSafe w c s ∧
  Memory.FramedTriple w s (scaleModSliceProg c) (2 * c.len) (Set.Ico c.base (c.base + c.len)) fun _
  t => t.frontier = s.frontier ∧ ∀ i < c.len, t.mem (c.base + i) = (c.scale * s.mem (c.base + i)) %
  c.mod2k := by
  let S : Set ℕ := Set.Ico c.base (c.base + c.len)
  have hloop := Memory.FramedTriple.iterate (body := scaleModStep) (safe := ScaleModStepSafe)
    (w := w) (d := c) (c := 2) (n := c.len) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      ∀ i < c.len, t.mem (c.base + i) = (c.scale * s.mem (c.base + i)) % c.mod2k)
    (fun k cur t => t.frontier = s.frontier ∧ cur = k ∧
      (∀ i < k, t.mem (c.base + i) = (c.scale * s.mem (c.base + i)) % c.mod2k) ∧
      (∀ i, k ≤ i → i < c.len → t.mem (c.base + i) = s.mem (c.base + i)))
    ⟨rfl, rfl, fun _ h => by omega, fun _ _ _ => rfl⟩
    (fun k hk cur t ⟨htfr, hcur, hdone, hrest⟩ _ => by
      subst cur
      have hcur_k : t.mem (c.base + k) = s.mem (c.base + k) := hrest k le_rfl hk
      have
       hmul_le : c.scale * s.mem (c.base + k) ≤ c.scale * B := Nat.mul_le_mul_left c.scale (hB k hk)
      have hrem_lt : (c.scale * s.mem (c.base + k)) % c.mod2k < c.mod2k := Nat.mod_lt _ hm_pos
      refine ⟨⟨hm_pos, hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
       (by dsimp only; rw [hcur_k]; exact hfit.of_le (by omega))⟩, ?_⟩
      unfold scaleModStep
      dsimp
       only
      refine (Memory.FramedTriple.read_bind (by omega) (c := 1) ?_).mono (by omega) fun _ _
       => id
      rw [hcur_k]
      refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k +
       1)) (by omega) (hfit.of_le (by omega)) (show c.base + k ∈ S from ⟨(by omega), (by omega)⟩)
       (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
      refine ⟨htfr, rfl, fun
       i hi => ?_, fun i hki hilen => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · rw [Function.update_of_ne (by omega)]
          exact hdone i hlt
        · rw [Function.update_self]
      · dsimp only
        rw [Function.update_of_ne (by omega)]
        exact hrest i (by omega) hilen)
    (fun _ t ⟨htfr, _, hdone, _⟩ _ => ⟨htfr, hdone⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold scaleModSliceProg
  refine
   (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0) h).mono
   (by omega) fun _ _ => id
/-- Arguments to `buildMuCoeffProg`. -/
structure BuildMuArgs where
  /-- Cyclotomic field degree `m = 2 * 3 ^ t`. -/
  m : ℕ
  /-- Ambient dimension `d`. -/
  d : ℕ
  /-- Binomial lift degree `k`. -/
  k : ℕ
  /-- Precomputed `2 ^ m`. -/
  pow2m : ℕ
  /-- Precomputed `2 ^ m + 2 ^ (m / 2) + 1`. -/
  modPoly : ℕ
  /-- Precomputed `2 ^ k`. -/
  mod2k : ℕ
  /-- Upper bound `stride ≥ monomialCount d k` spacing scratch buffers. -/
  stride : ℕ
  /-- Scratch base of size `d + 2 * stride + 2 * (k + 1)`, followed immediately by `accBase`. -/
  scratchBase : ℕ
/-- Word-level encoding of `BuildMuArgs`. -/
word_enc_structure encBuildMuArgs : BuildMuArgs where
  m : wordWords, d : wordWords, k : wordWords, pow2m : wordWords,
  modPoly : wordWords, mod2k : wordWords, stride : wordWords, scratchBase : wordWords
instance : WordEncoding BuildMuArgs := ⟨8, encBuildMuArgs⟩
private def muSeedStep (p : (BuildMuArgs × ℕ) × ℕ) : Memory.Prog ℕ :=
  let a := Prod.fst (Prod.fst p)
  let mMon := Prod.snd (Prod.fst p)
  let seed := Prod.snd p
  let bitBase := a.scratchBase
  let srcBase := a.scratchBase + a.d
  let dstBase := srcBase + a.stride
  let lenBase := dstBase + a.stride
  let nextLenBase := lenBase + (a.k + 1)
  let accBase := nextLenBase + (a.k + 1)
  do
    fillAghpBitsProg ⟨a.m, a.d, a.pow2m, a.modPoly, seed / a.pow2m, seed % a.pow2m, bitBase⟩
    let _ ← monomialVecProg ⟨bitBase, a.d, a.k, srcBase, dstBase, lenBase, nextLenBase⟩
    addSliceProg ((srcBase, accBase), mMon)
    pure (seed + 1)
private def MuSeedStepSafe (w : ℕ) (p : (BuildMuArgs × ℕ) × ℕ) (s : Memory.State) : Prop := let a :=
  (Prod.fst (Prod.fst p)); let mMon := (Prod.snd (Prod.fst p)); let seed := (Prod.snd p); let
  bitBase := (a.scratchBase)
  let srcBase := (a.scratchBase + a.d)
  let dstBase := (srcBase +
  a.stride)
  let lenBase := (dstBase + a.stride)
  let nextLenBase := (lenBase + (a.k + 1))
  let
  accBase := (nextLenBase + (a.k + 1))
  let ag : AghpBitsArgs := (⟨a.m, a.d, a.pow2m, a.modPoly,
  seed / a.pow2m, seed % a.pow2m, bitBase⟩)
  let mv : MonomialVecArgs := (⟨bitBase, a.d, a.k,
  srcBase, dstBase, lenBase, nextLenBase⟩)
  let s1 := ((Memory.spec 0).clientState s
  (fillAghpBitsProg ag)); let s2 := ((Memory.spec 0).clientState s1 (monomialVecProg mv)); 0 <
  a.pow2m ∧ Fits w (seed + 1) ∧ Fits w accBase ∧ FillAghpBitsSafe w ag s ∧ MonomialVecSafe w mv s1 ∧
  AddSliceSafe w ((srcBase, accBase), mMon) s2
private theorem muSeedStep_realizes :
    Realizes .exact muSeedStep WordEncoding.encode WordEncoding.encode MuSeedStepSafe (fun p _ =>
        let a := Prod.fst (Prod.fst p); a.d * (2 * a.m + a.k + 8) + 4) := by
  unfold muSeedStep
  realize [fillAghpBitsProg_realizes, monomialVecProg_realizes, addSliceProg_realizes]; all_goals
    rcases d with ⟨⟨a, mMon⟩, seed⟩
    rcases h with ⟨hp, hs1, hacc, hag, hmv, hadd⟩
    dsimp only at *
    first
    | omega | exact hacc.of_le (by omega) | nlinarith
private def muScaleLayerStep (p : BuildMuArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let a := Prod.fst p
  let q := Prod.fst (Prod.snd p)
  let off := Prod.snd (Prod.snd p)
  let lenBase := a.scratchBase + a.d + a.stride + a.stride
  let accBase := lenBase + (a.k + 1) + (a.k + 1)
  do
    let coeff ← layerModCoeffProg ((a.k, a.mod2k), q)
    let len ← Memory.read (lenBase + q)
    scaleModSliceProg ⟨accBase + off, coeff, a.mod2k, len⟩
    pure (q + 1, off + len)
private def MuScaleLayerStepSafe (w : ℕ) (p : BuildMuArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := (Prod.fst p)
  let q := (Prod.fst (Prod.snd p))
  let off := (Prod.snd (Prod.snd p))
  let
  lenBase := (a.scratchBase + a.d + a.stride + a.stride)
  let accBase := (lenBase + (a.k + 1) + (a.k
  + 1))
  let len := (s.mem (lenBase + q))
  let coeff := (layerModCoeff a.k q)
  q ≤ a.k ∧ Fits w (q +
  1) ∧ Fits w (lenBase + q) ∧ Fits w (accBase + off) ∧ Fits w (off + len) ∧ LayerModCoeffSafe w
  ((a.k, a.mod2k), q) s ∧ ScaleModSafe w ⟨accBase + off, coeff, a.mod2k, len⟩ s ∧ (Memory.spec
  0).clientResult s (layerModCoeffProg ((a.k, a.mod2k), q)) = coeff ∧ (Memory.spec 0).clientState s
  (layerModCoeffProg ((a.k, a.mod2k), q)) = s
private theorem muScaleLayerStep_realizes : Realizes .exact muScaleLayerStep WordEncoding.encode
  WordEncoding.encode MuScaleLayerStepSafe (fun p _ => (Prod.fst p).k + 8) := by
  unfold muScaleLayerStep; realize [layerModCoeffProg_realizes, scaleModSliceProg_realizes];
    all_goals
    rcases d with ⟨a, ⟨q, off⟩⟩
    rcases h with ⟨hqk, hq1, hlb, hacc, hoff, hlc, hsm, hr, hs⟩
    dsimp
     only at *
    simp only [hr, hs] at *
    first
    | fits | omega
/-- Compute `muCoeff t d k` into `accBase`, returning `monomialCount d k`. -/
def buildMuCoeffProg (a : BuildMuArgs) : Memory.Prog ℕ :=
  let bitBase := a.scratchBase
  let srcBase := a.scratchBase + a.d
  let dstBase := srcBase + a.stride
  let lenBase := dstBase + a.stride
  let nextLenBase := lenBase + (a.k + 1)
  let accBase := nextLenBase + (a.k + 1)
  do
    zeroFillProg (bitBase, a.d)
    let mMon ← monomialVecProg ⟨bitBase, a.d, a.k, srcBase, dstBase, lenBase, nextLenBase⟩
    zeroFillProg (accBase, mMon)
    let _ ← iterate muSeedStep (a, mMon) (a.pow2m * a.pow2m) 0
    let _ ← iterate muScaleLayerStep a (a.k + 1) (0, 0)
    pure mMon
/-- Realization safety for `buildMuCoeffProg`. -/
def BuildMuSafe (w : ℕ) (a : BuildMuArgs) (s : Memory.State) : Prop := let bitBase :=
  (a.scratchBase); let srcBase := (a.scratchBase + a.d); let dstBase := (srcBase + a.stride); let
  lenBase := (dstBase + a.stride)
  let nextLenBase := (lenBase + (a.k + 1))
  let accBase :=
  (nextLenBase + (a.k + 1)); let mv : MonomialVecArgs := (⟨bitBase, a.d, a.k, srcBase, dstBase,
  lenBase, nextLenBase⟩)
  let s1 := ((Memory.spec 0).clientState s (zeroFillProg (bitBase, a.d)))
  let mMon := ((Memory.spec 0).clientResult s1 (monomialVecProg mv))
  let s2 := ((Memory.spec
  0).clientState s1 (monomialVecProg mv))
  let s3 := ((Memory.spec 0).clientState s2 (zeroFillProg
  (accBase, mMon))); let s4 := ((Memory.spec 0).clientState s3 (iterate muSeedStep (a, mMon)
  (a.pow2m * a.pow2m) 0)); Fits w accBase ∧ Fits w (a.pow2m * a.pow2m) ∧ ZeroFillSafe w (bitBase,
  a.d) s ∧ MonomialVecSafe w mv s1 ∧ ZeroFillSafe w (accBase, mMon) s2 ∧ iterationSafe muSeedStep
  MuSeedStepSafe w (a, mMon) (a.pow2m * a.pow2m) 0 s3 ∧ iterationSafe muScaleLayerStep
  MuScaleLayerStepSafe w a (a.k + 1) (0, 0) s4
/-- Uniform `Realizes .exact` certificate for `buildMuCoeffProg`. -/
theorem buildMuCoeffProg_realizes : Realizes .exact buildMuCoeffProg WordEncoding.encode
  WordEncoding.encode BuildMuSafe (fun a _ => (a.pow2m * a.pow2m + 1) * (a.d * (2 * a.m + a.k + 8) +
  6) + (a.k + 1) * (a.k + 10) + 4) := by
  unfold buildMuCoeffProg
  realize [zeroFillProg_realizes, monomialVecProg_realizes, muSeedStep_realizes,
    muScaleLayerStep_realizes]; all_goals
    rcases h with ⟨hacc, hpSq, hzf1, hmv, hzf2, hit1, hit2⟩
    first
    | omega | fits
    | (rw [iterationWork_const,
        iterationWork_fst (f := fun x : BuildMuArgs => x.k + 8)]; nlinarith)
private theorem sum_range_sq_div_mod (p : ℕ) (hp : 0 < p) (f : ℕ → ℕ → ℕ) :
    (∑ seed ∈ Finset.range (p * p), f (seed / p) (seed % p)) =
      ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p, f x y := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [← Fintype.sum_prod_type (fun xy : Fin p × Fin p => f xy.1.val xy.2.val)]
  let e : Fin p × Fin p ≃ Fin (p * p) :=
    { toFun := fun xy => ⟨xy.1.val * p + xy.2.val, lt_of_lt_of_le
        (Nat.add_lt_add_left xy.2.isLt _) ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _
          xy.1.isLt)⟩
      invFun := fun s => (⟨s.val / p, Nat.div_lt_of_lt_mul s.isLt⟩, ⟨s.val % p, Nat.mod_lt _ hp⟩)
      left_inv := fun xy => by
        ext <;> dsimp only
        · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt xy.2.isLt, Nat.add_zero]
        · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt xy.2.isLt]
      right_inv := fun s =>
        Fin.ext (by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod s.val p) }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun xy _ => ?_
  have hdiv : (e xy).val / p = xy.1.val := by
    change (xy.1.val * p + xy.2.val) / p = xy.1.val
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt xy.2.isLt, Nat.add_zero]
  have hmod : (e xy).val % p = xy.2.val := by
    change (xy.1.val * p + xy.2.val) % p = xy.2.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt xy.2.isLt]
  rw [hdiv, hmod]
private theorem monomialVec_getElem_le_one {d k idx : ℕ} (x : Fin d → Bool)
    (hidx : idx < monomialCount d k) :
    (monomialVec d k x)[idx]'(by rw [length_monomialVec]; exact hidx) ≤ 1 := by
  obtain ⟨q, hq, i, hi, heq⟩ := exists_layer_decomp (M := k + 1) hidx
  have hget := getElem_flatten_layers (monomialLayer d x) (length_monomialLayer d x) hq hi
  simp only [monomialVec, heq]
  rw [hget]
  exact mem_monomialLayer_le_one _ _ _ (List.getElem_mem _)
private theorem muSeedStep_body_spec {w tParam k : ℕ} (a : BuildMuArgs) (s t : Memory.State)
    (hm : a.m = 2 * 3 ^ tParam) (hp2 : a.pow2m = 2 ^ a.m)
    (hpoly : a.modPoly = 2 ^ a.m + 2 ^ (a.m / 2) + 1)
    (hstride : monomialCount a.d a.k ≤ a.stride)
    (hfr : a.scratchBase + a.d + 2 * a.stride + 2 * (a.k + 1) + monomialCount a.d a.k ≤ s.frontier)
    (hfit : Fits w (2 ^ a.k * (2 ^ a.m * 2 ^ a.m + 4) + 4 * 2 ^ a.m +
      s.frontier + 2 * a.stride + a.d + a.m + a.k + 32))
    (hk : k < a.pow2m * a.pow2m) (htfr : t.frontier = s.frontier)
    (ht_acc : ∀ idx (hidx : idx < monomialCount a.d a.k),
      t.mem (a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1) + idx) =
        ∑ seed ∈ Finset.range k, (monomialVec a.d a.k
          (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
            rw [length_monomialVec]; exact hidx)) :
    let M := monomialCount a.d a.k
    let accBase := a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1)
    let lenBase := a.scratchBase + a.d + a.stride + a.stride
    let S : Set ℕ := Set.Ico a.scratchBase (accBase + M)
    MuSeedStepSafe w ((a, M), k) t ∧
    Memory.FramedTriple w t (muSeedStep ((a, M), k))
      ((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) + 3 * M) S fun cur' t' =>
      t'.frontier = s.frontier ∧ cur' = k + 1 ∧ (∀ q ≤ a.k, t'.mem (lenBase + q) = a.d.choose q) ∧
      (∀ idx (hidx : idx < M), t'.mem (accBase + idx) = ∑ seed ∈ Finset.range (k + 1),
        (monomialVec a.d a.k (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
          rw [length_monomialVec]; exact hidx)) := by
  intro M accBase lenBase S
  let bitBase := a.scratchBase
  let srcBase := a.scratchBase + a.d
  let dstBase := srcBase + a.stride
  let nextLenBase := lenBase + (a.k + 1)
  let mv : MonomialVecArgs := ⟨bitBase, a.d, a.k, srcBase, dstBase, lenBase, nextLenBase⟩
  let totSeeds := a.pow2m * a.pow2m
  have h2m_pos : 0 < a.pow2m := hp2 ▸ Nat.two_pow_pos a.m
  let ag : AghpBitsArgs := ⟨a.m, a.d, a.pow2m, a.modPoly, k / a.pow2m, k % a.pow2m, bitBase⟩
  obtain ⟨hag_s, hag_tr⟩ := fillAghpBitsProg_spec tParam ag t hm hp2 hpoly
    (by dsimp only [ag, bitBase, accBase] at hfr ⊢; rw [htfr]; omega)
    (hfit.of_le (by dsimp only [ag]; rw [htfr]; omega))
  obtain ⟨_, _, hmod_ag, ht1_fr, ht1_bits⟩ := framedTriple_iff_realization.mp hag_tr
  generalize ht1_def : (Memory.spec 0).clientState t (fillAghpBitsProg
    ag) = t1 at hmod_ag ht1_fr ht1_bits
  let rVec := aghpVec tParam a.d (k / a.pow2m) (k % a.pow2m)
  obtain ⟨hmv_s, hmv_tr⟩ := monomialVecProg_spec mv rVec t1
    (by dsimp only [mv, bitBase, srcBase]; omega) (by dsimp only [mv, srcBase, dstBase]; omega)
    (by dsimp only [mv, dstBase, lenBase]; omega) (by dsimp only [mv, lenBase, nextLenBase]; omega)
    (by dsimp only [mv, nextLenBase, lenBase, dstBase, srcBase, accBase] at hfr ⊢; rw [ht1_fr,
      htfr]; omega)
    ht1_bits (hfit.of_le (by dsimp only [mv]; rw [ht1_fr, htfr]; omega))
  obtain ⟨_, _, hmod_mv, ht2_fr, _, ht2_len, ht2_vec⟩ := framedTriple_iff_realization.mp hmv_tr
  generalize ht2_def : (Memory.spec 0).clientState t1 (monomialVecProg
    mv) = t2 at hmod_mv ht2_fr ht2_len ht2_vec
  dsimp only [mv] at ht2_len ht2_vec
  have ht2_acc : ∀ idx (hidx : idx < M), t2.mem (accBase + idx) = t.mem (accBase + idx) :=
    fun idx hidx => by
    rw [hmod_mv.2 _ (by dsimp only [accBase] at hfr ⊢; rw [ht1_fr, htfr]; omega)
      (by dsimp only [mv, srcBase, dstBase, lenBase, nextLenBase, accBase]; simp),
      hmod_ag.2 _ (by dsimp only [accBase] at hfr ⊢; rw [htfr]; omega)
      (by dsimp only [ag, bitBase, accBase]; simp; omega)]
  have ht2_sum_le : ∀ idx < M, t2.mem (accBase + idx) + t2.mem (srcBase + idx) ≤ totSeeds :=
    fun idx hidx => by
    rw [ht2_acc idx hidx, ht_acc idx hidx, ht2_vec idx hidx]
    have h1 : (∑ seed ∈ Finset.range k, (monomialVec a.d a.k
        (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
          rw [length_monomialVec]; exact hidx)) ≤ k :=
      (Finset.sum_le_sum fun _ _ => monomialVec_getElem_le_one _ hidx).trans (by simp)
    have h2 := monomialVec_getElem_le_one rVec hidx
    omega
  have hts_le : totSeeds ≤ 2 ^ a.k * (2 ^ a.m * 2 ^ a.m + 4) := by
    dsimp only [totSeeds]
    rw [hp2]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  obtain ⟨hadd_s, hadd_tr⟩ := addSliceProg_spec srcBase accBase M totSeeds t2
    (Or.inl (by dsimp only [srcBase, dstBase, lenBase, nextLenBase, accBase]; omega))
    (by rw [ht2_fr, ht1_fr, htfr]; dsimp only [srcBase, dstBase, lenBase, nextLenBase,
      accBase] at hfr ⊢; omega)
    (by rw [ht2_fr, ht1_fr, htfr]; dsimp only [accBase] at hfr ⊢; omega) ht2_sum_le
    (hfit.of_le (by rw [ht2_fr, ht1_fr, htfr]; omega))
  have hsub_ag : Set.Ico bitBase (bitBase + a.d) ⊆ S := fun z hz => by
    dsimp only [bitBase, S, accBase] at *
    simp at hz ⊢
    omega
  have hsub_mv : Set.Ico srcBase (nextLenBase + (a.k + 1)) ⊆ S := fun z hz => by
    dsimp only [srcBase, dstBase, lenBase, nextLenBase, accBase, S] at *
    simp at hz ⊢
    omega
  have hsub_add : Set.Ico accBase (accBase + M) ⊆ S := fun z hz => by
    simp [S] at hz ⊢
    omega
  refine ⟨⟨h2m_pos, hfit.of_le (by omega), hfit.of_le (by dsimp only [accBase] at hfr ⊢; omega),
    hag_s, by rw [ht1_def]; exact hmv_s, by rw [ht1_def, ht2_def]; exact hadd_s⟩, ?_⟩
  unfold muSeedStep
  dsimp only
  have hcost_step : a.d + ((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 8) + (3 * M + 0)) ≤
      (a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) + 3 * M := by
    have : (a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 8) + 2 * (a.d + 1) =
      (a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) := by ring
    omega
  refine (Memory.FramedTriple.seq hag_tr hsub_ag ?_).mono hcost_step fun _ _ => id
  rw [ht1_def]
  refine Memory.FramedTriple.seq hmv_tr hsub_mv ?_
  rw [ht2_def]
  refine Memory.FramedTriple.call hadd_tr hsub_add fun _ t3 ⟨ht3_fr, ht3_add⟩ hmod_add => ?_
  refine Memory.FramedTriple.pure (c := 0) ⟨ht3_fr.trans (ht2_fr.trans (ht1_fr.trans htfr)), rfl,
    fun q hq => ?_, fun idx hidx => ?_⟩
  · rw [hmod_add.2 _ (by rw [ht2_fr, ht1_fr, htfr]; dsimp only [lenBase, dstBase, srcBase,
      accBase] at hfr ⊢; omega)
      (by dsimp only [lenBase, nextLenBase, accBase]; simp; omega)]
    exact ht2_len q hq
  · rw [ht3_add idx hidx, ht2_acc idx hidx, ht_acc idx hidx, ht2_vec idx hidx,
      Finset.sum_range_succ]
private theorem muScaleLayerStep_body_spec {w tParam q : ℕ} (a : BuildMuArgs) (s s4 t :
  Memory.State)
    (hm : a.m = 2 * 3 ^ tParam) (hp2 : a.pow2m = 2 ^ a.m) (hmod2k : a.mod2k = 2 ^ a.k)
    (hstride : monomialCount a.d a.k ≤ a.stride)
    (hfr : a.scratchBase + a.d + 2 * a.stride + 2 * (a.k + 1) + monomialCount a.d a.k ≤ s.frontier)
    (hfit : Fits w (2 ^ a.k * (2 ^ a.m * 2 ^ a.m + 4) + 4 * 2 ^ a.m +
      s.frontier + 2 * a.stride + a.d + a.m + a.k + 32))
    (hqk : q < a.k + 1) (htfr : t.frontier = s.frontier)
    (hs4_acc : ∀ idx (hidx : idx < monomialCount a.d a.k),
      s4.mem (a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1) + idx) =
        ∑ seed ∈ Finset.range (a.pow2m * a.pow2m), (monomialVec a.d a.k
          (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
            rw [length_monomialVec]; exact hidx))
    (ht_len : ∀ r ≤ a.k, t.mem (a.scratchBase + a.d + a.stride + a.stride + r) = a.d.choose r)
    (hdone : ∀ r < q, r ≤ a.k → ∀ i (hi : i < a.d.choose r),
      t.mem (a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1) + (layerOffset a.d r
        + i)) =
        (muLayer tParam a.d a.k r)[i]'(by rw [length_muLayer]; exact hi))
    (hrest : ∀ idx, layerOffset a.d q ≤ idx → idx < monomialCount a.d a.k →
      t.mem (a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1) + idx) =
        s4.mem (a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1) + idx)) :
    let M := monomialCount a.d a.k
    let lenBase := a.scratchBase + a.d + a.stride + a.stride
    let accBase := lenBase + (a.k + 1) + (a.k + 1)
    let S : Set ℕ := Set.Ico a.scratchBase (accBase + M)
    MuScaleLayerStepSafe w (a, (q, layerOffset a.d q)) t ∧
    Memory.FramedTriple w t (muScaleLayerStep (a, (q,
      layerOffset a.d q))) (2 * M + 2) S fun st' u =>
      u.frontier = s.frontier ∧ Prod.fst st' = q + 1 ∧ Prod.snd st' = layerOffset a.d (q + 1) ∧
      (∀ r ≤ a.k, u.mem (lenBase + r) = a.d.choose r) ∧
      (∀ r < q + 1, r ≤ a.k → ∀ i (hi : i < a.d.choose r),
        u.mem (accBase + (layerOffset a.d r + i)) =
        (muLayer tParam a.d a.k r)[i]'(by rw [length_muLayer]; exact hi)) ∧
      (∀ idx, layerOffset a.d (q + 1) ≤ idx → idx < M → u.mem (accBase + idx) = s4.mem (accBase +
        idx)) := by
  intro M lenBase accBase S
  let totSeeds := a.pow2m * a.pow2m
  have h2k_pos : 0 < a.mod2k := hmod2k ▸ Nat.two_pow_pos a.k
  have hqk_le : q ≤ a.k := by omega
  have hoff_bound : layerOffset a.d (q + 1) ≤ M :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hqk)
  rw [layerOffset_succ] at hoff_bound
  obtain ⟨hlc_s, hlc_tr⟩ := layerModCoeffProg_spec a.k a.mod2k q t hmod2k hqk_le
    (hfit.of_le (by have :=
      Nat.le_mul_of_pos_right (2 ^ a.k) (by omega : 0 < 2 ^ a.m * 2 ^ a.m + 4); omega))
  obtain ⟨_, _, _, hlc_res, hlc_st⟩ := framedTriple_iff_realization.mp hlc_tr
  have hlen_mem : t.mem (lenBase + q) = a.d.choose q := ht_len q hqk_le
  let smArgs : ScaleModArgs :=
    ⟨accBase + layerOffset a.d q, layerModCoeff a.k q, a.mod2k, a.d.choose q⟩
  have hqb := layerOffset_le_monomialCount (d := a.d) (k := a.k) le_rfl
    (show q + 1 ≤ a.k + 1 by omega)
  rw [layerOffset_succ] at hqb
  have hsm_bound : ∀ i < a.d.choose q, t.mem (accBase + layerOffset a.d q + i) ≤ totSeeds :=
    fun i hi => by
    have hidx_lt : layerOffset a.d q + i < M := by dsimp only [M]; omega
    rw [Nat.add_assoc, hrest _ (by omega) hidx_lt, hs4_acc _ hidx_lt]
    exact (Finset.sum_le_sum fun _ _ => monomialVec_getElem_le_one _ hidx_lt).trans (by
      simp [totSeeds])
  obtain ⟨hsm_s, hsm_tr⟩ := scaleModSliceProg_spec smArgs totSeeds t h2k_pos
    (by dsimp only [smArgs]; rw [htfr]; omega) hsm_bound
    (hfit.of_le (by
      dsimp only [smArgs]; rw [htfr, hmod2k]
      have hmul_le : layerModCoeff a.k q * totSeeds ≤ 2 ^ a.k * (2 ^ a.m * 2 ^ a.m) := by
        dsimp only [totSeeds]
        rw [hp2]
        exact Nat.mul_le_mul (layerModCoeff_lt a.k q).le le_rfl
      have hdist : 2 ^ a.k * (2 ^ a.m * 2 ^ a.m + 4) =
          2 ^ a.k * (2 ^ a.m * 2 ^ a.m) + 4 * 2 ^ a.k := by ring
      omega))
  have hsub_sm : Set.Ico smArgs.base (smArgs.base + smArgs.len) ⊆ S := fun z hz => by
    dsimp only [smArgs, S] at *
    simp at hz ⊢
    omega
  refine ⟨⟨hqk_le, hfit.of_le (by dsimp only; omega),
    hfit.of_le (by dsimp only; omega),
    hfit.of_le (by dsimp only; omega),
    hfit.of_le (by dsimp only; rw [hlen_mem]; omega),
    hlc_s, by rw [hlen_mem]; exact hsm_s, hlc_res, hlc_st⟩, ?_⟩
  unfold muScaleLayerStep
  dsimp only
  refine (Memory.FramedTriple.call_eq hlc_tr (Set.empty_subset S) (c₂ := 2 * M + 2)
    (Memory.FramedTriple.read_bind (by rw [htfr]; omega) (c :=
      2 * M + 1) ?_)).mono (by omega) fun _ _ => id
  rw [hlen_mem]
  have hsm_len : smArgs.len = a.d.choose q := rfl
  refine (Memory.FramedTriple.call hsm_tr hsub_sm fun _ u ⟨hu_fr, hu_sm⟩ hmod_sm =>
    Memory.FramedTriple.pure (c := 0) ?_).mono (by rw [hsm_len]; omega) fun _ _ => id
  refine ⟨hu_fr.trans htfr, rfl, (layerOffset_succ a.d q).symm, fun r hr => ?_, fun r hr hrk i hi =>
    ?_,
    fun idx hlo hhi => ?_⟩
  · rw [hmod_sm.2 _ (by rw [htfr]; omega) (by dsimp only [smArgs, lenBase, accBase]; simp; omega)]
    exact ht_len r hr
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | hr_eq
    · have hr_off : layerOffset a.d r + i < layerOffset a.d q := by
        have h1 : layerOffset a.d (r + 1) ≤ layerOffset a.d q :=
          Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
        rw [layerOffset_succ] at h1
        omega
      rw [hmod_sm.2 _ (by rw [htfr]; omega) (by dsimp only [smArgs]; simp; omega)]
      exact hdone r hlt hrk i hi
    · subst r
      have hsm_i := hu_sm i hi
      dsimp only [smArgs] at hsm_i
      rw [← Nat.add_assoc, hsm_i, Nat.add_assoc, hrest _ (by omega) (by omega),
        hs4_acc _ (by omega), hmod2k]
      have hmu_get : (muLayer tParam a.d a.k q)[i]'(by rw [length_muLayer]; exact hi) =
          (layerModCoeff a.k q * ∑ x ∈ Finset.range (2 ^ (2 * 3 ^ tParam)),
            ∑ y ∈ Finset.range (2 ^ (2 * 3 ^ tParam)),
              (monomialLayer a.d (aghpVec tParam a.d x y) q)[i]'(by
                rw [length_monomialLayer]; exact hi)) %
            2 ^ a.k := List.getElem_ofFn ..
      rw [hmu_get]
      congr 2
      rw [hp2, ← hm]
      have hsum_eq : (∑ seed ∈ Finset.range (2 ^ a.m * 2 ^ a.m),
          (monomialVec a.d a.k (aghpVec tParam a.d (seed / 2 ^ a.m) (seed % 2 ^ a.m)))[layerOffset
            a.d q + i]'(by
            rw [length_monomialVec]; omega)) = ∑ seed ∈ Finset.range (2 ^ a.m * 2 ^ a.m),
          (monomialLayer a.d (aghpVec tParam a.d (seed / 2 ^ a.m) (seed % 2 ^ a.m)) q)[i]'(by
            rw [length_monomialLayer]; exact hi) :=
        Finset.sum_congr rfl fun _ _ => getElem_flatten_layers _ (length_monomialLayer a.d _) hqk hi
      rw [hsum_eq]
      exact sum_range_sq_div_mod (2 ^ a.m) (Nat.two_pow_pos a.m) fun x y =>
        (monomialLayer a.d (aghpVec tParam a.d x y) q)[i]'(by rw [length_monomialLayer]; exact hi)
  · rw [layerOffset_succ] at hlo
    rw [hmod_sm.2 _ (by rw [htfr]; omega) (by dsimp only [smArgs]; simp; omega)]
    exact hrest idx (by omega) hhi
private theorem buildMuCoeff_cost_le (d k M totSeeds : ℕ) :
    d + ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + (M +
      (((d + 1) * ((4 * k + 2) * M + 5 * k + 10) + 3 * M) * totSeeds +
        ((2 * M + 2) * (k + 1) + 0)))) ≤
      (totSeeds + 2) * ((d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 3 * M + 4) := by
  set stepB := (d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 3 * M + 4
  have hstep1 : ((d + 1) * ((4 * k + 2) * M + 5 * k + 10) + 3 * M) * totSeeds ≤
      totSeeds * stepB := by
    rw [Nat.mul_comm _ totSeeds]
    refine Nat.mul_le_mul_left totSeeds ?_
    dsimp only [stepB]
    have := Nat.mul_le_mul_left (d + 1)
      (show (4 * k + 2) * M + 5 * k + 10 ≤ (4 * k + 2) * M + 5 * k + 12 by omega)
    omega
  have hstep2 : d + (d + 1) * ((4 * k + 2) * M + 5 * k + 8) + M ≤ stepB := by
    dsimp only [stepB]
    have : (d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 4 * (d + 1) =
        (d + 1) * ((4 * k + 2) * M + 5 * k + 12) := by ring
    omega
  have hstep3 : (2 * M + 2) * (k + 1) ≤ stepB := by
    dsimp only [stepB]
    have h1 : (2 * M + 2) * (k + 1) = 2 * (k * M) + 2 * M + 2 * k + 2 := by ring
    have h2 : (4 * k + 2) * M + 5 * k + 12 = 4 * (k * M) + 2 * M + 5 * k + 12 := by ring
    have h3 := Nat.le_mul_of_pos_left ((4 * k + 2) * M + 5 * k + 12) (by omega : 0 < d + 1)
    omega
  have hrhs : (totSeeds + 2) * stepB = totSeeds * stepB + stepB + stepB := by ring
  linarith only [hstep1, hstep2, hstep3, hrhs]
private theorem buildMuCoeff_seed_loop_spec {w tParam mMon : ℕ} (a : BuildMuArgs)
    (s s3 : Memory.State) (hm : a.m = 2 * 3 ^ tParam) (hp2 : a.pow2m = 2 ^ a.m)
    (hpoly : a.modPoly = 2 ^ a.m + 2 ^ (a.m / 2) + 1)
    (hstride : monomialCount a.d a.k ≤ a.stride)
    (hfr : a.scratchBase + a.d + 2 * a.stride + 2 * (a.k + 1) + monomialCount a.d a.k ≤ s.frontier)
    (hfit : Fits w (2 ^ a.k * (2 ^ a.m * 2 ^ a.m + 4) + 4 * 2 ^ a.m +
      s.frontier + 2 * a.stride + a.d + a.m + a.k + 32))
    (hmMon_eq : mMon = monomialCount a.d a.k) (hs3_fr_eq : s3.frontier = s.frontier)
    (hs3_len : ∀ q ≤ a.k, s3.mem (a.scratchBase + a.d + a.stride + a.stride + q) = a.d.choose q)
    (hs3_acc0 : ∀ idx < mMon, s3.mem
      (a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1) + idx) = 0) :
    let M := monomialCount a.d a.k
    let lenBase := a.scratchBase + a.d + a.stride + a.stride
    let accBase := lenBase + (a.k + 1) + (a.k + 1)
    let S : Set ℕ := Set.Ico a.scratchBase (accBase + M)
    let totSeeds := a.pow2m * a.pow2m
    iterationSafe muSeedStep MuSeedStepSafe w (a, mMon) totSeeds 0 s3 ∧
    Memory.FramedTriple w s3 (iterate muSeedStep (a, mMon) totSeeds 0)
      (((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) + 3 * M) * totSeeds) S fun _ t =>
      t.frontier = s.frontier ∧ (∀ q ≤ a.k, t.mem (lenBase + q) = a.d.choose q) ∧
      (∀ idx (hidx : idx < M), t.mem (accBase + idx) = ∑ seed ∈ Finset.range totSeeds,
        (monomialVec a.d a.k (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
          rw [length_monomialVec]; exact hidx)) := by
  intro M lenBase accBase S totSeeds
  exact Memory.FramedTriple.iterate (body := muSeedStep) (safe := MuSeedStepSafe)
    (w := w) (d := (a, mMon)) (c := (a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) + 3 * M)
    (n := totSeeds) (a₀ := 0) (s := s3) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ (∀ q ≤ a.k, t.mem (lenBase + q) = a.d.choose q) ∧
      (∀ idx (hidx : idx < M), t.mem (accBase + idx) = ∑ seed ∈ Finset.range totSeeds,
        (monomialVec a.d a.k (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
          rw [length_monomialVec]; exact hidx)))
    (fun k cur t =>
      t.frontier = s.frontier ∧ cur = k ∧ (∀ q ≤ a.k, t.mem (lenBase + q) = a.d.choose q) ∧
      (∀ idx (hidx : idx < M), t.mem (accBase + idx) = ∑ seed ∈ Finset.range k,
        (monomialVec a.d a.k (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
          rw [length_monomialVec]; exact hidx)))
    ⟨hs3_fr_eq, rfl, hs3_len, fun idx hidx => by
      simp only [Finset.range_zero, Finset.sum_empty]; exact hs3_acc0 idx (by omega)⟩
    (fun k hk cur t ⟨htfr, hcur, _, ht_acc⟩ _ => by
      subst cur; rw [hmMon_eq]
      exact muSeedStep_body_spec a s t hm hp2 hpoly hstride hfr hfit hk htfr ht_acc)
    (fun _ t ⟨htfr, _, hlen, hacc⟩ _ => ⟨htfr, hlen, hacc⟩)

private theorem buildMuCoeff_scale_loop_spec {w tParam : ℕ} (a : BuildMuArgs)
    (s s4 : Memory.State) (hm : a.m = 2 * 3 ^ tParam) (hp2 : a.pow2m = 2 ^ a.m)
    (hmod2k : a.mod2k = 2 ^ a.k) (hstride : monomialCount a.d a.k ≤ a.stride)
    (hfr : a.scratchBase + a.d + 2 * a.stride + 2 * (a.k + 1) + monomialCount a.d a.k ≤ s.frontier)
    (hfit : Fits w (2 ^ a.k * (2 ^ a.m * 2 ^ a.m + 4) + 4 * 2 ^ a.m +
      s.frontier + 2 * a.stride + a.d + a.m + a.k + 32))
    (hs4_fr : s4.frontier = s.frontier)
    (hs4_len : ∀ q ≤ a.k, s4.mem (a.scratchBase + a.d + a.stride + a.stride + q) = a.d.choose q)
    (hs4_acc : ∀ idx (hidx : idx < monomialCount a.d a.k),
      s4.mem (a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1) + idx) =
        ∑ seed ∈ Finset.range (a.pow2m * a.pow2m),
          (monomialVec a.d a.k (aghpVec tParam a.d (seed / a.pow2m) (seed % a.pow2m)))[idx]'(by
            rw [length_monomialVec]; exact hidx)) :
    let M := monomialCount a.d a.k
    let accBase := a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1)
    let S : Set ℕ := Set.Ico a.scratchBase (accBase + M)
    iterationSafe muScaleLayerStep MuScaleLayerStepSafe w a (a.k + 1) (0, 0) s4 ∧
    Memory.FramedTriple w s4 (iterate muScaleLayerStep a (a.k + 1) (0, 0))
      ((2 * M + 2) * (a.k + 1)) S fun _ t =>
      t.frontier = s.frontier ∧ ∀ r ≤ a.k, ∀ i (hi : i < a.d.choose r),
        t.mem (accBase + (layerOffset a.d r + i)) = (muLayer tParam a.d a.k r)[i]'(by
          rw [length_muLayer]; exact hi) := by
  intro M accBase S
  let lenBase := a.scratchBase + a.d + a.stride + a.stride
  exact Memory.FramedTriple.iterate (body := muScaleLayerStep)
    (safe := MuScaleLayerStepSafe) (w := w) (d := a) (c := 2 * M + 2) (n := a.k + 1) (a₀ := (0, 0))
    (s := s4) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ ∀ r ≤ a.k, ∀ i (hi : i < a.d.choose r),
      t.mem (accBase + (layerOffset a.d r + i)) = (muLayer tParam a.d a.k r)[i]'(by
        rw [length_muLayer]; exact hi))
    (fun q st t => t.frontier = s.frontier ∧ Prod.fst st = q ∧ Prod.snd st = layerOffset a.d q ∧
      (∀ r ≤ a.k, t.mem (lenBase + r) = a.d.choose r) ∧
      (∀ r < q, r ≤ a.k → ∀ i (hi : i < a.d.choose r), t.mem (accBase + (layerOffset a.d r + i)) =
        (muLayer tParam a.d a.k r)[i]'(by rw [length_muLayer]; exact hi)) ∧
      (∀ idx, layerOffset a.d q ≤ idx → idx < M → t.mem (accBase + idx) = s4.mem (accBase + idx)))
    ⟨hs4_fr, rfl, by simp [layerOffset], hs4_len, fun _ h => by omega, fun _ _ _ => rfl⟩
    (fun q hqk st t ⟨htfr, hfq, hsoff, ht_len, hdone, hrest⟩ _ => by
      obtain ⟨q0, off0⟩ := st; dsimp only at hfq hsoff; subst q0 off0
      exact muScaleLayerStep_body_spec a s s4 t hm hp2 hmod2k hstride hfr hfit hqk htfr hs4_acc
        ht_len hdone hrest)
    (fun _ t ⟨htfr, _, _, _, hdone, _⟩ _ => ⟨htfr, fun r hr i hi =>
      hdone r (Nat.lt_succ_of_le hr) hr i hi⟩)

/-- Exact specification for `buildMuCoeffProg`: writes `muCoeff tParam a.d a.k` into `accBase`. -/
theorem buildMuCoeffProg_spec {w : ℕ} (tParam : ℕ) (a : BuildMuArgs) (s : Memory.State)
    (hm : a.m = 2 * 3 ^ tParam) (hp2 : a.pow2m = 2 ^ a.m)
    (hpoly : a.modPoly = 2 ^ a.m + 2 ^ (a.m / 2) + 1) (hmod2k : a.mod2k = 2 ^ a.k)
    (hstride : monomialCount a.d a.k ≤ a.stride) (hfr : a.scratchBase + a.d + 2 * a.stride + 2 *
    (a.k + 1) + monomialCount a.d a.k ≤ s.frontier)
    (hfit : Fits w (2 ^ a.k * (2 ^ a.m * 2 ^ a.m + 4) + 4 * 2 ^ a.m +
      s.frontier + 2 * a.stride + a.d + a.m + a.k + 32)) : let M := monomialCount a.d a.k
    let accBase := a.scratchBase + a.d + a.stride + a.stride + (a.k + 1) + (a.k + 1)
    BuildMuSafe w a s ∧ Memory.FramedTriple w s (buildMuCoeffProg a)
      ((a.pow2m * a.pow2m + 2) * ((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 12) + 3 * M + 4))
      (Set.Ico a.scratchBase (accBase + M)) fun res t => t.frontier = s.frontier ∧ res = M ∧
        ∀ idx (hidx : idx < M), t.mem (accBase + idx) =
            (muCoeff tParam a.d a.k)[idx]'(by rw [length_muCoeff]; exact hidx) := by
  intro M accBase
  let bitBase := a.scratchBase
  let srcBase := a.scratchBase + a.d
  let dstBase := srcBase + a.stride
  let lenBase := dstBase + a.stride
  let nextLenBase := lenBase + (a.k + 1)
  let mv : MonomialVecArgs := ⟨bitBase, a.d, a.k, srcBase, dstBase, lenBase, nextLenBase⟩
  let S : Set ℕ := Set.Ico a.scratchBase (accBase + M)
  obtain ⟨hzf1_s, hzf1_tr⟩ := zeroFillProg_spec bitBase a.d s
    (by dsimp only [bitBase, accBase] at hfr ⊢; omega)
    (hfit.of_le (by dsimp only [bitBase, accBase] at hfr ⊢; omega))
  obtain ⟨_, _, hmod_zf1, hs1_fr, hs1_zero⟩ := framedTriple_iff_realization.mp hzf1_tr
  generalize hs1_def : (Memory.spec 0).clientState s (zeroFillProg (bitBase, a.d)) = s1
    at hmod_zf1 hs1_fr hs1_zero
  obtain ⟨hmv0_s, hmv0_tr⟩ := monomialVecProg_spec mv (fun _ => false) s1
    (by dsimp only [mv, bitBase, srcBase]; omega) (by dsimp only [mv, srcBase, dstBase]; omega)
    (by dsimp only [mv, dstBase, lenBase]; omega) (by dsimp only [mv, lenBase, nextLenBase]; omega)
    (by dsimp only [mv, nextLenBase, dstBase, srcBase, accBase] at hfr ⊢; rw [hs1_fr]; omega)
    (fun j => by dsimp only [mv]; rw [hs1_zero j.val j.isLt]; rfl)
    (hfit.of_le (by dsimp only [mv]; rw [hs1_fr]; omega))
  obtain ⟨_, _, hmod_mv0, hs2_fr, hmMon_eq, hs2_len, _⟩ := framedTriple_iff_realization.mp hmv0_tr
  generalize hmMon_def : (Memory.spec 0).clientResult s1 (monomialVecProg mv) = mMon at hmMon_eq
  generalize hs2_def : (Memory.spec 0).clientState s1 (monomialVecProg mv) = s2
    at hmod_mv0 hs2_fr hs2_len
  dsimp only [mv] at hmMon_eq hs2_len
  obtain ⟨hzf2_s, hzf2_tr⟩ := zeroFillProg_spec accBase mMon s2
    (by rw [hmMon_eq, hs2_fr, hs1_fr]; dsimp only [accBase]; omega)
    (hfit.of_le (by rw [hmMon_eq]; dsimp only [accBase] at hfr ⊢; omega))
  obtain ⟨_, _, hmod_zf2, hs3_fr, hs3_acc0⟩ := framedTriple_iff_realization.mp hzf2_tr
  generalize hs3_def : (Memory.spec 0).clientState s2 (zeroFillProg (accBase, mMon)) = s3
    at hmod_zf2 hs3_fr hs3_acc0
  have hs3_fr_eq : s3.frontier = s.frontier := hs3_fr.trans (hs2_fr.trans hs1_fr)
  have hs3_len : ∀ q ≤ a.k, s3.mem (lenBase + q) = a.d.choose q := fun q hq => by
    rw [hmod_zf2.2 _ (by rw [hs2_fr, hs1_fr]; dsimp only [lenBase, dstBase, srcBase,
      accBase] at hfr ⊢; omega) (by dsimp only [lenBase, nextLenBase, accBase]; simp; omega)]
    exact hs2_len q hq
  let totSeeds := a.pow2m * a.pow2m
  obtain ⟨hseed_s, hseed_tr⟩ := buildMuCoeff_seed_loop_spec a s s3 hm hp2 hpoly hstride hfr hfit
    hmMon_eq hs3_fr_eq hs3_len hs3_acc0
  obtain ⟨_, _, hmod_seed, hs4_fr, hs4_len, hs4_acc⟩ := framedTriple_iff_realization.mp hseed_tr
  generalize hs4_def : (Memory.spec 0).clientState s3 (iterate muSeedStep (a, mMon) totSeeds 0) = s4
    at hmod_seed hs4_fr hs4_len hs4_acc
  obtain ⟨hscale_s, hscale_tr⟩ := buildMuCoeff_scale_loop_spec a s s4 hm hp2 hmod2k hstride hfr hfit
    hs4_fr hs4_len hs4_acc
  have hsub1 : Set.Ico bitBase (bitBase + a.d) ⊆ S :=
    Set.Ico_subset_Ico le_rfl (by dsimp only [bitBase, accBase]; omega)
  have hsub2 : Set.Ico srcBase (nextLenBase + (a.k + 1)) ⊆ S :=
    Set.Ico_subset_Ico (by dsimp only [srcBase]; omega)
      (by dsimp only [nextLenBase, lenBase, dstBase, srcBase, accBase]; omega)
  have hsub3 : Set.Ico accBase (accBase + mMon) ⊆ S :=
    Set.Ico_subset_Ico (by dsimp only [accBase]; omega) (by rw [hmMon_eq])
  have htot_fit : Fits w (a.pow2m * a.pow2m) := by
    rw [hp2]
    have := (Nat.le_add_right (2 ^ a.m * 2 ^ a.m) 4).trans
      (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow (n := a.k)))
    exact hfit.of_le (by omega)
  refine ⟨⟨hfit.of_le (by omega), htot_fit, hzf1_s, by rw [hs1_def]; exact hmv0_s,
    by rw [hs1_def, hmMon_def, hs2_def]; exact hzf2_s,
    by rw [hs1_def, hmMon_def, hs2_def, hs3_def]; exact hseed_s,
    by rw [hs1_def, hmMon_def, hs2_def, hs3_def, hs4_def]; exact hscale_s⟩, ?_⟩
  unfold buildMuCoeffProg
  refine (Memory.FramedTriple.seq (c₂ := (a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 8) + (mMon +
    (((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) + 3 * M) * totSeeds +
      ((2 * M + 2) * (a.k + 1) + 0)))) hzf1_tr hsub1 ?_).mono
    (hmMon_eq ▸ buildMuCoeff_cost_le a.d a.k M totSeeds) fun _ _ => id
  rw [hs1_def]
  refine Memory.FramedTriple.seq (c₂ := mMon + (((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) +
    3 * M) * totSeeds + ((2 * M + 2) * (a.k + 1) + 0))) hmv0_tr hsub2 ?_
  rw [hmMon_def, hs2_def]
  refine Memory.FramedTriple.seq (c₂ := ((a.d + 1) * ((4 * a.k + 2) * M + 5 * a.k + 10) + 3 * M) *
    totSeeds + ((2 * M + 2) * (a.k + 1) + 0)) hzf2_tr hsub3 ?_
  rw [hs3_def]
  refine Memory.FramedTriple.seq (c₂ := (2 * M + 2) * (a.k + 1) + 0) hseed_tr subset_rfl ?_
  rw [hs4_def]
  refine Memory.FramedTriple.call hscale_tr subset_rfl fun _ t ⟨htfr, hlayers⟩ _ =>
    Memory.FramedTriple.pure (c := 0) ⟨htfr, hmMon_eq, fun idx hidx => ?_⟩
  obtain ⟨q, hq, i, hi, rfl⟩ := exists_layer_decomp (M := a.k + 1) hidx
  exact (hlayers q (by omega) i hi).trans
    (getElem_flatten_layers (muLayer tParam a.d a.k) (length_muLayer tParam a.d a.k) hq hi).symm
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
