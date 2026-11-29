/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Computability.RE
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Computability with Simultaneous-Messages Preprocessing

This module defines two-party simultaneous-messages computability (`BSMComputable`) for binary
languages `L ⊆ {0, 1}* × {0, 1}*` with message length bound `m : ℕ → ℕ` and a partial computable
referee, proves closure under complement, and constructs a `(2n + 1)`-bit simultaneous-messages
protocol for every recursively enumerable (and hence every co-recursively enumerable) language.

## Main definitions

* `BSMComputable`: simultaneous-messages computability of `L ⊆ {0, 1}* × {0, 1}*` with message
  size `m` and a halting partial computable referee on all encoded message pairs.

## Main results

* `BSMComputable.compl`: closure of `BSMComputable` under complement.
* `bsmComputable_of_re`: every recursively enumerable binary language is `BSMComputable` with
  message size `2 * n + 1`.
* `bsmComputable_of_coRE`: every co-recursively enumerable binary language is `BSMComputable`
  with message size `2 * n + 1`.
-/

public section

namespace Cslib.Communication.BSM

/-- A language `L ⊆ {0, 1}* × {0, 1}*` is BSM-computable with message size `m : ℕ → ℕ` if
Alice maps `x` to an `m |x|`-bit string, Bob maps `y` to an `m |y|`-bit string, and there is a
partial computable referee `carol` that halts on every valid message pair `(alice x, bob y)` and
outputs `decide ((x, y) ∈ L)`. -/
def BSMComputable (m : ℕ → ℕ) (L : Set (List Bool × List Bool)) : Prop :=
  ∃ (alice bob : List Bool → List Bool) (carol : List Bool × List Bool →. Bool),
    (∀ x, (alice x).length = m x.length) ∧
    (∀ y, (bob y).length = m y.length) ∧
    Partrec carol ∧
    ∀ x y, (by classical exact decide ((x, y) ∈ L)) ∈ carol (alice x, bob y)

/-- BSM-computability is closed under complement. -/
theorem BSMComputable.compl {m : ℕ → ℕ} {L : Set (List Bool × List Bool)}
    (h : BSMComputable m L) : BSMComputable m Lᶜ := by
  classical
  rcases h with ⟨alice, bob, carol, ha, hb, hcarol, hcorr⟩
  refine ⟨alice, bob, fun p => (carol p).map Bool.not, ha, hb,
    hcarol.map (Primrec.not.to_comp.comp Computable.snd), fun x y => ?_⟩
  have hmem := Part.mem_map Bool.not (hcorr x y)
  have hnot : (!decide ((x, y) ∈ L)) =
      @decide ((x, y) ∈ Lᶜ) (Classical.propDecidable ((x, y) ∈ Lᶜ)) := by
    by_cases hxy : (x, y) ∈ L <;> simp [hxy]
  rwa [hnot] at hmem

/-! ### Fixed-width binary encoding and enumeration of strings of length `≤ n` -/

/-- Little-endian binary encoding of `k` in exactly `w` bits. -/
private def toBitsFixed : ℕ → ℕ → List Bool
  | 0, _ => []
  | w + 1, k => decide (k % 2 = 1) :: toBitsFixed w (k / 2)

/-- Decode a little-endian bitstring into a natural number. -/
private def fromBits : List Bool → ℕ
  | [] => 0
  | b :: bs => cond b 1 0 + 2 * fromBits bs

private lemma length_toBitsFixed (w k : ℕ) : (toBitsFixed w k).length = w := by
  induction w generalizing k with
  | zero => rfl
  | succ w ih => simp [toBitsFixed, ih]

private lemma fromBits_toBitsFixed (w k : ℕ) (hk : k < 2 ^ w) :
    fromBits (toBitsFixed w k) = k := by
  induction w generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    simp [toBitsFixed, fromBits, hk]
  | succ w ih =>
    have hdiv : k / 2 < 2 ^ w := by
      have : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
      omega
    simp only [toBitsFixed, fromBits, ih (k / 2) hdiv]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega

private lemma primrec_fromBits : Primrec fromBits := by
  have hstep : Primrec₂ (fun (_ : List Bool) (sb : ℕ × Bool) => cond sb.2 1 0 + 2 * sb.1) :=
    Primrec.nat_add.comp
      (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  have hfold : Primrec (fun l : List Bool =>
      l.reverse.foldl (fun (acc : ℕ) (b : Bool) => cond b 1 0 + 2 * acc) 0) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const 0) hstep
  refine hfold.of_eq fun l => ?_
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons, fromBits, ih]

/-- All bitstrings of length at most `n`. -/
private def allStringsLe : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let prev := allStringsLe n
    [] :: (prev.map (false :: ·) ++ prev.map (true :: ·))

private lemma mem_allStringsLe {n : ℕ} {s : List Bool} :
    s ∈ allStringsLe n ↔ s.length ≤ n := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp [allStringsLe]
  | succ n ih =>
    cases s with
    | nil => simp [allStringsLe]
    | cons b t =>
      cases b <;> simp [allStringsLe, ih]

private lemma nodup_allStringsLe (n : ℕ) : (allStringsLe n).Nodup := by
  induction n with
  | zero => simp [allStringsLe]
  | succ n ih =>
    simp only [allStringsLe, List.nodup_cons, List.mem_append, List.mem_map, not_or,
      not_exists, not_and, List.nodup_append]
    refine ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩,
      ih.map (List.cons_injective), ih.map (List.cons_injective), ?_⟩
    intro a ha b hb hab
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab

private lemma length_allStringsLe (n : ℕ) : (allStringsLe n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [allStringsLe]
  | succ n ih =>
    simp only [allStringsLe, List.length_cons, List.length_append, List.length_map, ih]
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    omega

private lemma primrec_allStringsLe : Primrec allStringsLe := by
  have hstep : Primrec₂ (fun (_ : ℕ) (prev : List (List Bool)) =>
      ([] : List Bool) :: (prev.map (false :: ·) ++ prev.map (true :: ·))) := by
    have hmapF : Primrec (fun p : ℕ × List (List Bool) => p.2.map (false :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
    have hmapT : Primrec (fun p : ℕ × List (List Bool) => p.2.map (true :: ·)) :=
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const true) Primrec.snd)
    exact Primrec.list_cons.comp (Primrec.const ([] : List Bool))
      (Primrec.list_append.comp hmapF hmapT)
  refine (Primrec.nat_rec₁ ([[]] : List (List Bool)) hstep).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [allStringsLe, ih]

private lemma primrec_list_take : Primrec₂ (fun (n : ℕ) (l : List Bool) => l.take n) := by
  have hstep : Primrec₂ (fun (p : ℕ × List Bool) (sb : (List Bool × ℕ) × Bool) =>
      if sb.1.2 < p.1 then (sb.2 :: sb.1.1, sb.1.2 + 1) else sb.1) := by
    have hcond : PrimrecPred (fun q : (ℕ × List Bool) × (List Bool × ℕ) × Bool =>
        q.2.1.2 < q.1.1) :=
      Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    have htrue : Primrec (fun q : (ℕ × List Bool) × (List Bool × ℕ) × Bool =>
        (q.2.2 :: q.2.1.1, q.2.1.2 + 1)) :=
      Primrec.pair
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have hfalse : Primrec (fun q : (ℕ × List Bool) × (List Bool × ℕ) × Bool => q.2.1) :=
      Primrec.fst.comp Primrec.snd
    exact Primrec.ite hcond htrue hfalse
  have hfold : Primrec (fun p : ℕ × List Bool =>
      p.2.foldl (fun (acc : List Bool × ℕ) (b : Bool) =>
        if acc.2 < p.1 then (b :: acc.1, acc.2 + 1) else acc) (([] : List Bool), (0 : ℕ))) :=
    Primrec.list_foldl Primrec.snd (Primrec.const (([] : List Bool), (0 : ℕ))) hstep
  refine (Primrec.list_reverse.comp (Primrec.fst.comp hfold)).of_eq fun ⟨n, l⟩ => ?_
  have hgen : ∀ (l : List Bool) (acc : List Bool) (k : ℕ),
      (l.foldl (fun (st : List Bool × ℕ) (b : Bool) =>
        if st.2 < n then (b :: st.1, st.2 + 1) else st) (acc, k)).1.reverse =
      acc.reverse ++ l.take (n - k) := by
    intro l
    induction l with
    | nil => intro acc k; simp
    | cons a t ih =>
      intro acc k
      simp only [List.foldl_cons]
      by_cases hkn : k < n
      · simp only [hkn, ↓reduceIte, ih]
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp only [hkn, ↓reduceIte]
        have hsub : n - k = 0 := by omega
        rw [hsub, List.take_zero, List.append_nil]
        have hconst : ∀ (u : List Bool) (st : List Bool × ℕ), ¬(st.2 < n) →
            u.foldl (fun (st : List Bool × ℕ) (b : Bool) =>
              if st.2 < n then (b :: st.1, st.2 + 1) else st) st = st := by
          intro u
          induction u with
          | nil => intro st _; rfl
          | cons b u ihu =>
            intro st hst
            simp [List.foldl_cons, hst, ihu st hst]
        rw [hconst t (acc, k) hkn]
  simpa using hgen l [] 0

private lemma primrec_list_drop : Primrec₂ (fun (n : ℕ) (l : List Bool) => l.drop n) := by
  have hstep : Primrec₂ (fun (p : ℕ × List Bool) (sb : (List Bool × ℕ) × Bool) =>
      if sb.1.2 < p.1 then (sb.1.1, sb.1.2 + 1) else (sb.2 :: sb.1.1, sb.1.2 + 1)) := by
    have hcond : PrimrecPred (fun q : (ℕ × List Bool) × (List Bool × ℕ) × Bool =>
        q.2.1.2 < q.1.1) :=
      Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    have htrue : Primrec (fun q : (ℕ × List Bool) × (List Bool × ℕ) × Bool =>
        (q.2.1.1, q.2.1.2 + 1)) :=
      Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    have hfalse : Primrec (fun q : (ℕ × List Bool) × (List Bool × ℕ) × Bool =>
        (q.2.2 :: q.2.1.1, q.2.1.2 + 1)) :=
      Primrec.pair
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.succ.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    exact Primrec.ite hcond htrue hfalse
  have hfold : Primrec (fun p : ℕ × List Bool =>
      p.2.foldl (fun (acc : List Bool × ℕ) (b : Bool) =>
        if acc.2 < p.1 then (acc.1, acc.2 + 1) else (b :: acc.1, acc.2 + 1))
        (([] : List Bool), (0 : ℕ))) :=
    Primrec.list_foldl Primrec.snd (Primrec.const (([] : List Bool), (0 : ℕ))) hstep
  refine (Primrec.list_reverse.comp (Primrec.fst.comp hfold)).of_eq fun ⟨n, l⟩ => ?_
  have hgen : ∀ (l : List Bool) (acc : List Bool) (k : ℕ),
      (l.foldl (fun (st : List Bool × ℕ) (b : Bool) =>
        if st.2 < n then (st.1, st.2 + 1) else (b :: st.1, st.2 + 1)) (acc, k)).1.reverse =
      acc.reverse ++ l.drop (n - k) := by
    intro l
    induction l with
    | nil => intro acc k; simp
    | cons a t ih =>
      intro acc k
      simp only [List.foldl_cons]
      by_cases hkn : k < n
      · simp only [hkn, ↓reduceIte, ih]
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, List.drop_succ_cons]
      · simp only [hkn, ↓reduceIte, ih]
        have hsub1 : n - k = 0 := by omega
        have hsub2 : n - (k + 1) = 0 := by omega
        rw [hsub1, hsub2, List.drop_zero, List.drop_zero, List.reverse_cons,
          List.append_assoc, List.singleton_append]
  simpa using hgen l [] 0

/-- **Simultaneous-messages computability of RE languages**:
Every recursively enumerable language `L ⊆ {0, 1}* × {0, 1}*` is BSM-computable with message
size `2 * n + 1`. -/
theorem bsmComputable_of_re {L : Set (List Bool × List Bool)}
    (hL : REPred (fun p : List Bool × List Bool => p ∈ L)) :
    BSMComputable (fun n => 2 * n + 1) L := by
  classical
  have hcode_ex : ∃ c : Nat.Partrec.Code,
      ∀ p : List Bool × List Bool, p ∈ L ↔ (c.eval (Encodable.encode p)).Dom := by
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hL)
    refine ⟨c, fun p => ?_⟩
    have h := congrArg Part.Dom (congrFun hc (Encodable.encode p))
    simpa [Encodable.decode₂_encode, Part.assert] using h.symm
  obtain ⟨c, hc⟩ := hcode_ex
  let accepts (t : ℕ) (p : List Bool × List Bool) : Bool :=
    (c.evaln t (Encodable.encode p)).isSome
  have haccepts_sound : ∀ t p, accepts t p = true → p ∈ L := by
    intro t p h
    simp only [accepts, Option.isSome_iff_exists] at h
    obtain ⟨v, hv⟩ := h
    exact (hc p).mpr (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
  have haccepts_complete : ∀ p, p ∈ L → ∃ t, accepts t p = true := by
    intro p hp
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp ((hc p).mp hp)
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨t, by simp only [accepts, Option.isSome_iff_exists]; exact ⟨v, ht⟩⟩
  have haccepts_mono : ∀ {t₁ t₂ : ℕ} {p}, t₁ ≤ t₂ → accepts t₁ p = true → accepts t₂ p = true := by
    intro t₁ t₂ p hle h1
    simp only [accepts, Option.isSome_iff_exists] at h1 ⊢
    obtain ⟨v, hv⟩ := h1
    exact ⟨v, Nat.Partrec.Code.evaln_mono hle hv⟩
  let countA (x : List Bool) : ℕ :=
    ((allStringsLe x.length).filter fun y' => decide ((x, y') ∈ L)).length
  let countB (y : List Bool) : ℕ :=
    ((allStringsLe y.length).filter fun x' => decide ((x', y) ∈ L)).length
  let alice (x : List Bool) : List Bool := x ++ toBitsFixed (x.length + 1) (countA x)
  let bob (y : List Bool) : List Bool := y ++ toBitsFixed (y.length + 1) (countB y)
  have hcountA_lt : ∀ x, countA x < 2 ^ (x.length + 1) := by
    intro x
    calc countA x ≤ (allStringsLe x.length).length := List.length_filter_le _ _
      _ = 2 ^ (x.length + 1) - 1 := length_allStringsLe x.length
      _ < 2 ^ (x.length + 1) := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
  have hcountB_lt : ∀ y, countB y < 2 ^ (y.length + 1) := by
    intro y
    calc countB y ≤ (allStringsLe y.length).length := List.length_filter_le _ _
      _ = 2 ^ (y.length + 1) - 1 := length_allStringsLe y.length
      _ < 2 ^ (y.length + 1) := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
  let decX (msg : List Bool) : List Bool := msg.take (msg.length / 2)
  let decCnt (msg : List Bool) : ℕ := fromBits (msg.drop (msg.length / 2))
  have hdecX_alice : ∀ x, decX (alice x) = x := by
    intro x
    have hlen : (alice x).length = 2 * x.length + 1 := by
      simp [alice, length_toBitsFixed]; omega
    have hhalf : (alice x).length / 2 = x.length := by omega
    dsimp only [decX]
    rw [hhalf]
    simp [alice]
  have hdecCnt_alice : ∀ x, decCnt (alice x) = countA x := by
    intro x
    have hlen : (alice x).length = 2 * x.length + 1 := by
      simp [alice, length_toBitsFixed]; omega
    have hhalf : (alice x).length / 2 = x.length := by omega
    dsimp only [decCnt]
    rw [hhalf]
    simp only [alice, List.drop_left]
    exact fromBits_toBitsFixed _ _ (hcountA_lt x)
  have hdecX_bob : ∀ y, decX (bob y) = y := by
    intro y
    have hlen : (bob y).length = 2 * y.length + 1 := by
      simp [bob, length_toBitsFixed]; omega
    have hhalf : (bob y).length / 2 = y.length := by omega
    dsimp only [decX]
    rw [hhalf]
    simp [bob]
  have hdecCnt_bob : ∀ y, decCnt (bob y) = countB y := by
    intro y
    have hlen : (bob y).length = 2 * y.length + 1 := by
      simp [bob, length_toBitsFixed]; omega
    have hhalf : (bob y).length / 2 = y.length := by omega
    dsimp only [decCnt]
    rw [hhalf]
    simp only [bob, List.drop_left]
    exact fromBits_toBitsFixed _ _ (hcountB_lt y)
  let ready (p : List Bool × List Bool) (t : ℕ) : Bool :=
    let x := decX p.1
    let cntA := decCnt p.1
    let y := decX p.2
    let cntB := decCnt p.2
    if y.length ≤ x.length then
      decide (cntA ≤ ((allStringsLe x.length).filter fun y' => accepts t (x, y')).length)
    else
      decide (cntB ≤ ((allStringsLe y.length).filter fun x' => accepts t (x', y)).length)
  let carol (p : List Bool × List Bool) : Part Bool :=
    (Nat.rfind (fun t => (Part.some (ready p t) : Part Bool))).map fun t =>
      accepts t (decX p.1, decX p.2)
  have hprim_decX : Primrec decX :=
    primrec_list_take.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)) Primrec.id
  have hprim_decCnt : Primrec decCnt :=
    primrec_fromBits.comp
      (primrec_list_drop.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))
        Primrec.id)
  have hprim_accepts : Primrec (fun q : ℕ × (List Bool × List Bool) => accepts q.1 q.2) :=
    Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const c))
          (Primrec.encode.comp Primrec.snd)))
  have hprim_countA_step : Primrec (fun q : (List Bool × List Bool) × ℕ =>
      ((allStringsLe (decX q.1.1).length).filter fun y' =>
        accepts q.2 (decX q.1.1, y')).length) := by
    have hstepA : Primrec₂ (fun (q : (List Bool × List Bool) × ℕ) (sb : ℕ × List Bool) =>
        cond (accepts q.2 (decX q.1.1, sb.2)) (sb.1 + 1) sb.1) :=
      Primrec.cond
        (hprim_accepts.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair (hprim_decX.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.snd))))
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)
    have hfold := Primrec.list_foldl
      (primrec_allStringsLe.comp (Primrec.list_length.comp (hprim_decX.comp
        (Primrec.fst.comp Primrec.fst))))
      (Primrec.const (0 : ℕ)) hstepA
    refine hfold.of_eq fun q => ?_
    have haux : ∀ (l : List (List Bool)) (P : List Bool → Bool) (k : ℕ),
        l.foldl (fun acc y' => cond (P y') (acc + 1) acc) k = k + (l.filter P).length := by
      intro l P
      induction l with
      | nil => intro k; simp
      | cons a t ih =>
        intro k
        simp only [List.foldl_cons, List.filter_cons]
        cases hPa : P a
        · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [Bool.cond_true, ↓reduceIte, List.length_cons, ih]; omega
    simpa using haux _ _ 0
  have hprim_countB_step : Primrec (fun q : (List Bool × List Bool) × ℕ =>
      ((allStringsLe (decX q.1.2).length).filter fun x' =>
        accepts q.2 (x', decX q.1.2)).length) := by
    have hstepB : Primrec₂ (fun (q : (List Bool × List Bool) × ℕ) (sb : ℕ × List Bool) =>
        cond (accepts q.2 (sb.2, decX q.1.2)) (sb.1 + 1) sb.1) :=
      Primrec.cond
        (hprim_accepts.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.snd)
            (hprim_decX.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))))
        (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)
    have hfold := Primrec.list_foldl
      (primrec_allStringsLe.comp (Primrec.list_length.comp (hprim_decX.comp
        (Primrec.snd.comp Primrec.fst))))
      (Primrec.const (0 : ℕ)) hstepB
    refine hfold.of_eq fun q => ?_
    have haux : ∀ (l : List (List Bool)) (P : List Bool → Bool) (k : ℕ),
        l.foldl (fun acc x' => cond (P x') (acc + 1) acc) k = k + (l.filter P).length := by
      intro l P
      induction l with
      | nil => intro k; simp
      | cons a t ih =>
        intro k
        simp only [List.foldl_cons, List.filter_cons]
        cases hPa : P a
        · simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [Bool.cond_true, ↓reduceIte, List.length_cons, ih]; omega
    simpa using haux _ _ 0
  have hprim_ready : Primrec (fun q : (List Bool × List Bool) × ℕ => ready q.1 q.2) := by
    have hcmp : PrimrecPred (fun q : (List Bool × List Bool) × ℕ =>
        (decX q.1.2).length ≤ (decX q.1.1).length) :=
      Primrec.nat_le.comp
        (Primrec.list_length.comp (hprim_decX.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.list_length.comp (hprim_decX.comp (Primrec.fst.comp Primrec.fst)))
    have hbranchA : Primrec (fun q : (List Bool × List Bool) × ℕ =>
        decide (decCnt q.1.1 ≤ ((allStringsLe (decX q.1.1).length).filter fun y' =>
          accepts q.2 (decX q.1.1, y')).length)) :=
      (Primrec.nat_le.comp
        (hprim_decCnt.comp (Primrec.fst.comp Primrec.fst))
        hprim_countA_step).decide
    have hbranchB : Primrec (fun q : (List Bool × List Bool) × ℕ =>
        decide (decCnt q.1.2 ≤ ((allStringsLe (decX q.1.2).length).filter fun x' =>
          accepts q.2 (x', decX q.1.2)).length)) :=
      (Primrec.nat_le.comp
        (hprim_decCnt.comp (Primrec.snd.comp Primrec.fst))
        hprim_countB_step).decide
    exact Primrec.ite hcmp hbranchA hbranchB
  have hcarol_partrec : Partrec carol := by
    have hrfind : Partrec (fun p : List Bool × List Bool =>
        Nat.rfind fun t => (Part.some (ready p t) : Part Bool)) :=
      Partrec.rfind hprim_ready.to_comp.partrec
    have hout : Computable (fun q : (List Bool × List Bool) × ℕ =>
        accepts q.2 (decX q.1.1, decX q.1.2)) :=
      (hprim_accepts.comp (Primrec.pair Primrec.snd
        (Primrec.pair (hprim_decX.comp (Primrec.fst.comp Primrec.fst))
          (hprim_decX.comp (Primrec.snd.comp Primrec.fst))))).to_comp
    exact hrfind.map hout
  have hfilter_eq_mem : ∀ {l : List (List Bool)} (_ : l.Nodup) {P Q : List Bool → Bool},
      (∀ z ∈ l, P z = true → Q z = true) →
      (l.filter Q).length ≤ (l.filter P).length →
      ∀ z ∈ l, P z = Q z := by
    intro l hnd P Q hsub hlen z hzl
    have hfin_sub : (l.filter P).toFinset ⊆ (l.filter Q).toFinset := by
      intro w hw
      rw [List.mem_toFinset, List.mem_filter] at hw ⊢
      exact ⟨hw.1, hsub w hw.1 hw.2⟩
    have hcard : (l.filter Q).toFinset.card ≤ (l.filter P).toFinset.card := by
      rw [List.toFinset_card_of_nodup (hnd.filter P), List.toFinset_card_of_nodup (hnd.filter Q)]
      exact hlen
    have hfin_eq : (l.filter P).toFinset = (l.filter Q).toFinset :=
      Finset.eq_of_subset_of_card_le hfin_sub hcard
    have hm : z ∈ (l.filter P).toFinset ↔ z ∈ (l.filter Q).toFinset := by rw [hfin_eq]
    simpa [List.mem_toFinset, hzl] using hm
  have hexists_horizon : ∀ (l : List (List Bool)) (f : List Bool → List Bool × List Bool),
      ∃ T : ℕ, ∀ z ∈ l, f z ∈ L → accepts T (f z) = true := by
    intro l f
    induction l with
    | nil => exact ⟨0, fun _ h => by simp at h⟩
    | cons a t ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases ha : f a ∈ L
      · obtain ⟨Ta, hTa⟩ := haccepts_complete (f a) ha
        refine ⟨max T Ta, fun z hz hL' => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact haccepts_mono (le_max_right _ _) hTa
        · exact haccepts_mono (le_max_left _ _) (hT z hzt hL')
      · refine ⟨T, fun z hz hL' => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzt
        · exact (ha hL').elim
        · exact hT z hzt hL'
  refine ⟨alice, bob, carol, ?_, ?_, hcarol_partrec, ?_⟩
  · intro x; simp [alice, length_toBitsFixed]; omega
  · intro y; simp [bob, length_toBitsFixed]; omega
  · intro x y
    have hex_ready : ∃ t, ready (alice x, bob y) t = true := by
      by_cases hyx : y.length ≤ x.length
      · obtain ⟨T, hT⟩ := hexists_horizon (allStringsLe x.length) (fun y' => (x, y'))
        refine ⟨T, ?_⟩
        simp only [ready, hdecX_alice, hdecCnt_alice, hdecX_bob, hyx, ↓reduceIte]
        refine decide_eq_true ?_
        have hsub : ((allStringsLe x.length).filter fun y' => decide ((x, y') ∈ L)).toFinset ⊆
            ((allStringsLe x.length).filter fun y' => accepts T (x, y')).toFinset := by
          intro y' hy'
          rw [List.mem_toFinset, List.mem_filter] at hy' ⊢
          exact ⟨hy'.1, hT y' hy'.1 (of_decide_eq_true hy'.2)⟩
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup ((nodup_allStringsLe _).filter _),
          List.toFinset_card_of_nodup ((nodup_allStringsLe _).filter _)] at hcard
        exact hcard
      · obtain ⟨T, hT⟩ := hexists_horizon (allStringsLe y.length) (fun x' => (x', y))
        refine ⟨T, ?_⟩
        simp only [ready, hdecX_alice, hdecX_bob, hdecCnt_bob, hyx, ↓reduceIte]
        refine decide_eq_true ?_
        have hsub : ((allStringsLe y.length).filter fun x' => decide ((x', y) ∈ L)).toFinset ⊆
            ((allStringsLe y.length).filter fun x' => accepts T (x', y)).toFinset := by
          intro x' hx'
          rw [List.mem_toFinset, List.mem_filter] at hx' ⊢
          exact ⟨hx'.1, hT x' hx'.1 (of_decide_eq_true hx'.2)⟩
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup ((nodup_allStringsLe _).filter _),
          List.toFinset_card_of_nodup ((nodup_allStringsLe _).filter _)] at hcard
        exact hcard
    let pf : ℕ →. Bool := fun t => Part.some (ready (alice x, bob y) t)
    have hdom : (Nat.rfind pf).Dom := by
      rw [Nat.rfind_dom]
      obtain ⟨T, hT⟩ := hex_ready
      exact ⟨T, by simp [pf, hT], fun _ => trivial⟩
    let t0 := (Nat.rfind pf).get hdom
    have ht0_mem : t0 ∈ Nat.rfind pf := Part.get_mem hdom
    have ht0_ready : ready (alice x, bob y) t0 = true := by
      have := Nat.rfind_spec ht0_mem
      simpa [pf] using this
    have hres : accepts t0 (decX (alice x), decX (bob y)) = decide ((x, y) ∈ L) := by
      simp only [hdecX_alice, hdecX_bob]
      simp only [ready, hdecX_alice, hdecCnt_alice, hdecX_bob, hdecCnt_bob] at ht0_ready
      by_cases hyx : y.length ≤ x.length
      · simp only [hyx, ↓reduceIte] at ht0_ready
        have hlen := of_decide_eq_true ht0_ready
        exact hfilter_eq_mem (nodup_allStringsLe x.length)
          (fun y' _ ha => decide_eq_true (haccepts_sound t0 (x, y') ha))
          hlen y (mem_allStringsLe.mpr hyx)
      · simp only [hyx, ↓reduceIte] at ht0_ready
        have hlen := of_decide_eq_true ht0_ready
        exact hfilter_eq_mem (nodup_allStringsLe y.length)
          (fun x' _ ha => decide_eq_true (haccepts_sound t0 (x', y) ha))
          hlen x (mem_allStringsLe.mpr (by omega))
    rw [← hres]
    exact Part.mem_map (fun t => accepts t (decX (alice x), decX (bob y))) ht0_mem

/-- Co-recursively enumerable dual: every
co-r.e. language is BSM-computable with message size `2 * n + 1`. -/
theorem bsmComputable_of_coRE {L : Set (List Bool × List Bool)}
    (hL : REPred (fun p : List Bool × List Bool => p ∈ Lᶜ)) :
    BSMComputable (fun n => 2 * n + 1) L := by
  have h := (bsmComputable_of_re hL).compl
  simpa using h

/-- Non-degenerate witness: the equality language `{(x, x)}` is recursively enumerable and hence
BSM-computable with message size `2 * n + 1`. -/
theorem exists_nondegenerate_bsm_computable_RE :
    BSMComputable (fun n => 2 * n + 1) {p : List Bool × List Bool | p.1 = p.2} := by
  refine bsmComputable_of_re ?_
  have hprim : PrimrecPred (fun p : List Bool × List Bool => p.1 = p.2) :=
    Primrec.eq.comp Primrec.fst Primrec.snd
  exact hprim.computablePred.to_re

end Cslib.Communication.BSM
