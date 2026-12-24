/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.GenericRAM.Function
import CslibFrontier.Computability.GenericRAM.SparseMemory.FromList

/-!
# Slice output of an exact Real RAM

Dropping the first pair reuses the input payload. For a nonempty list the program writes a
new length header over the first pair's second coordinate and returns that address. For an
empty list it returns the original header. The two cases use seven and three instructions,
respectively, including halt.
-/

set_option linter.privateModule false

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private noncomputable abbrev points : ValueEncoding real (List (ℝ × ℝ)) :=
  encList (encProd encReal encReal)

private noncomputable def dropFirst : Program real 3 :=
  [.op (.load 1 0),
   .branch (.test .wordEq ![1, 0]) 6,
   .op (.const 2 (.word 1)),
   .op (.alu .wordSub 1 ![1, 2]),
   .op (.const 2 (.word 2)),
   .op (.store 2 1),
   .halt 2]

private theorem dropFirst_correct (l : List (ℝ × ℝ)) (w : ℕ) (hw : 6 < 2 ^ w)
    (hi : InputFits w (points.encode l)) (mem : ℕ → real.Value)
    (hmem0 : InitialMemory w (points.encode l) mem) :
    ∃ n, ExecutesSlice w dropFirst ⟨0, Data.init (.inl 0) mem⟩
      (points.encode l.tail) n ∧ n ≤ 7 := by
  have hlen : l.length < 2 ^ w := by
    have h := hi.2 (.inl l.length) (by simp [points])
    simpa [admissible] using h
  have hhead : mem 0 = .inl l.length :=
    (hmem0.mem_eq_getElem (i := 0) (by simp [points])).trans (encList_getElem_zero _ l)
  let s : State real 3 := ⟨0, Data.init (.inl 0) mem⟩
  let loaded := s.data.set 1 (.inl l.length)
  have hload : Next w dropFirst s ⟨1, loaded⟩ := by
    simp! [Next, step, dropFirst, s, loaded, Op.eval, Outcome.continue, real, model, address,
      Data.init, Data.move, admissible, hhead, show 0 < 2 ^ w by omega,
      show 1 < 2 ^ w by omega, hlen]
  have hhalt {x : Data real 3} {ptr : ℕ} (hp : ptr < 2 ^ w) (hx : x.regs 2 = .inl ptr) :
      step w dropFirst ⟨6, x⟩ = .halt (.inl ptr) := by
    simp! [step, dropFirst, real, model, hw, hx, admissible, hp]
  cases l with
  | nil =>
    have hbranch : Next w dropFirst ⟨1, loaded⟩ ⟨6, loaded⟩ := by
      simp! [Next, step, dropFirst, Cond.eval, Outcome.continue, real, model,
        evalTest, admissible, Function.comp_def, Fin.forall_fin_two,
        loaded, s, Data.init, Data.set, show 0 < 2 ^ w by omega, show 1 < 2 ^ w by omega, hw]
    have hr : Runs w dropFirst s ⟨6, loaded⟩ 2 :=
      (Relation.RelatesInSteps.single hbranch).head _ _ _ _ hload
    refine ⟨3, executesSlice_of_runs hr (hhalt (by omega) ?_) (by omega) ?_ ?_ ?_, by decide⟩
    · rfl
    · simpa [points] using (show 1 ≤ 2 ^ w by omega)
    · exact hmem0.1
    · exact hi.2
  | cons p l =>
    let decrement := (loaded.set 2 (.inl 1)).set 1 (.inl l.length)
    let pointer := decrement.set 2 (.inl 2)
    let stored := pointer.write 2 (.inl l.length)
    have hlen' : l.length + 1 < 2 ^ w := hlen
    have hn : l.length < 2 ^ w := by omega
    have hbranch : Next w dropFirst ⟨1, loaded⟩ ⟨2, loaded⟩ := by
      simp! [Next, step, dropFirst, Cond.eval, Outcome.continue, real, model, evalTest,
        admissible, Function.comp_def, Fin.forall_fin_two, loaded, s, Data.init, Data.set, hlen',
        show 0 < 2 ^ w by omega, show 1 < 2 ^ w by omega, show 2 < 2 ^ w by omega]
    have hone : Next w dropFirst ⟨2, loaded⟩ ⟨3, loaded.set 2 (.inl 1)⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, Data.put, constant,
        admissible, show 1 < 2 ^ w by omega, show 2 < 2 ^ w by omega, show 3 < 2 ^ w by omega]
    have hsub : Next w dropFirst ⟨3, loaded.set 2 (.inl 1)⟩ ⟨4, decrement⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, Data.put, Data.set,
        evalOp, admissible, Function.comp_def, Fin.forall_fin_two, decrement, loaded,
        hlen', hn, show 1 < 2 ^ w by omega, show 3 < 2 ^ w by omega, show 4 < 2 ^ w by omega]
    have htwo : Next w dropFirst ⟨4, decrement⟩ ⟨5, pointer⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, Data.put, constant,
        admissible, pointer, show 2 < 2 ^ w by omega, show 4 < 2 ^ w by omega,
        show 5 < 2 ^ w by omega]
    have hstore : Next w dropFirst ⟨5, pointer⟩ ⟨6, stored⟩ := by
      simp! [Next, step, dropFirst, Op.eval, Outcome.continue, real, model, address, admissible,
        pointer, decrement, stored, Data.set, hn, show 2 < 2 ^ w by omega,
        show 5 < 2 ^ w by omega, hw]
    have hr : Runs w dropFirst s ⟨6, stored⟩ 6 :=
      (((((Relation.RelatesInSteps.single hstore).head _ _ _ _ htwo).head _ _ _ _ hsub).head
        _ _ _ _ hone).head _ _ _ _ hbranch).head _ _ _ _ hload
    have hvalues : ∀ v ∈ points.encode l, admissible w v = true := by
      intro v hv
      rw [encList_encode] at hv
      rcases List.mem_cons.1 hv with rfl | hv
      · simp [admissible, hn]
      · exact hi.2 v (by simp [points, List.flatMap_cons, hv])
    have hroom : 2 + (points.encode l).length ≤ 2 ^ w := by
      have h := hi.1
      simp only [points, encList_encode, List.length_cons, List.flatMap_cons, encProd_encode,
        encField_encode, List.cons_append, List.nil_append] at h ⊢
      omega
    have hmem : OutputsSlice stored.mem 2 (points.encode l) := by
      have hin : OutputsSlice s.data.mem 0 (points.encode (p :: l)) := hmem0.1
      have htail : OutputsSlice s.data.mem 3 (l.flatMap (encProd encReal encReal).encode) := by
        simp only [points, encList_encode, List.flatMap_cons, encProd_encode, encField_encode,
          List.cons_append, List.nil_append, outputsSlice_cons] at hin
        obtain ⟨_, _, _, htail⟩ := hin
        exact htail
      rw [encList_encode]
      refine outputsSlice_cons.mpr ⟨by simp [stored, Data.write], ?_⟩
      refine htail.congr fun j hj _ => ?_
      exact Function.update_of_ne (show j ≠ 2 by omega) _ _
    exact ⟨7, executesSlice_of_runs hr (hhalt (by omega) rfl) (by omega) hroom hmem hvalues,
      le_rfl⟩

private theorem dropFirst_at_logWidth (size : List (ℝ × ℝ) → ℕ) (T : ℕ → ℕ)
    (l : List (ℝ × ℝ)) (w : ℕ) (hw : Cslib.WordRAM.logWidth 3 (size l) ≤ w)
    (hi : InputFits w (points.encode l)) (mem : ℕ → real.Value)
    (hmem0 : InitialMemory w (points.encode l) mem) :
    ∃ n, ExecutesSlice w dropFirst ⟨0, Data.init (.inl 0) mem⟩
      (points.encode l.tail) n ∧ n ≤ 7 * (T (size l) + 1) := by
  have hw' : 3 ≤ w := by unfold Cslib.WordRAM.logWidth at hw; omega
  have hp : (2 : ℕ) ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw'
  obtain ⟨n, hexec, hn⟩ := dropFirst_correct l w (by omega) hi mem hmem0
  exact ⟨n, hexec, hn.trans (Nat.le_mul_of_pos_right 7 (Nat.succ_pos _))⟩

example : UniformComputableInOLogWord points points List.tail List.length (fun _ => 1) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) (dropFirst_at_logWidth List.length (fun _ => 1))

example : RealComputableInO (List.tail (α := ℝ × ℝ)) (fun _ => 1) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) (dropFirst_at_logWidth points.size (fun _ => 1))

example : RealComputableInO (List.tail (α := ℝ × ℝ)) (fun n => n * Nat.log 2 n) := by
  exact UniformComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst (by decide)
    (by decide) (dropFirst_at_logWidth points.size (fun n => n * Nat.log 2 n))

example : RealSearchComputableInO (fun l : List (ℝ × ℝ) => l ≠ [])
    (fun l out => ∃ p, l = p :: out) (fun _ => 1) (size := List.length) := by
  apply UniformSearchComputableInOLogWord.of_program (k := 3) (c := 7) dropFirst
    (by decide) (by decide)
  rintro (_ | ⟨p, l⟩) hl
  · exact (hl rfl).elim
  · exact ⟨l, ⟨p, rfl⟩, dropFirst_at_logWidth List.length (fun _ => 1) (p :: l)⟩

example :
    (HasValueEncoding.encoding (M := real) (α := Option (ℕ ⊕ Bool))).encode
      (some (.inr true)) = [.inl 1, .inl 1, .inl 1] := by
  change (encOption (encSum encRealWord encRealBool)).encode _ = _
  simp

example (mem : ℕ → real.Value) (ptr n : ℕ) (xs : List real.Value)
    (hword : mem ptr = .inl n) (hrest : OutputsSlice mem (ptr + 1) xs) :
    OutputsSlice mem ptr (encRealWord.encode n ++ xs) := by
  apply outputsSlice_append.mpr
  exact ⟨by simpa using hword, by simpa using hrest⟩

example (l : List (ℕ × ℝ)) :
    (encList (encProd encRealWord encReal)).size l = l.length * 2 + 1 :=
  encList_size_of_fixedLength _ (by simp) l

example {d : ℕ} (l : List (EuclideanSpace ℝ (Fin d))) :
    (encList (encEuclidean d)).size l = l.length * d + 1 :=
  encList_size_of_fixedLength _ (by simp) l

example {n w : ℕ} (hw : Cslib.WordRAM.logWidth 3 n ≤ w) : 3 * n < 2 ^ w :=
  Cslib.WordRAM.mul_lt_two_pow_of_logWidth_le (K := 3)
    (by simpa only [show Nat.log 2 3 + 2 = 3 by decide] using hw)

example (k : ℕ) : 1 ≤ 2 ^ Cslib.WordRAM.logWidth k 0 := by
  simpa using Cslib.WordRAM.two_pow_logWidth_ge_pow k 0

example {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (HasValueEncoding.encoding (M := real)).encode v =
      List.ofFn (fun i : Fin d => .inr (v i)) :=
  encEuclidean_encode v

example :
    ExecutesSlice (M := real) (r := 1) 0 [.halt 0] (.initList (.inl 0) []) [] 1 ∧
      Executes (M := real) (r := 1) 0 [.halt 0] (.initList (.inr 0) []) (.inr 0) 1 ∧
      ¬ ExecutesSlice (M := real) (r := 1) 0 [.halt 0] (.initList (.inr 0) []) [] 1 := by
  constructor
  · exact executesSlice_of_runs (ptr := 0) (.refl _) rfl (by decide) (by decide)
      (by simp) (by simp)
  · let s : State real 1 := .initList (.inr 0) []
    have hhalt : Executes (M := real) 0 [.halt 0] s (.inr 0) 1 := .halt rfl
    refine ⟨hhalt, ?_⟩
    rintro ⟨t, m, v, ptr, hr, hh, hn, haddr, _, _⟩
    have hv : Executes (M := real) 0 [.halt 0] s v 1 := ⟨t, m, hr, hh, hn⟩
    rw [(hv.unique hhalt).1] at haddr
    change none = some ptr at haddr
    cases haddr

example (l : List (ℝ × ℝ)) (i : ℕ) :
    (State.initList (M := real) (r := 3) (.inl 0) (points.encode l)).data.mem i =
      SparseMemory.read (.inl 0) i (SparseMemory.tabulateFrom 0 (points.encode l)) := by
  change (points.encode l).getD i (.inl 0) = _
  simp [SparseMemory.read_tabulateFrom]

/-! ## Nonuniform width-bounded literal family and oversized-denominator boundary -/

private def unitDenRat (m : ℕ) (hm : 0 < m) : ℚ :=
  ⟨1, m, hm.ne', Nat.coprime_one_left m⟩

private noncomputable def boundedLiteralFamily (w : ℕ) : Program real 3 :=
  if h : 3 ≤ w then
    have hm : 0 < 2 ^ w - 1 := by
      have : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    [.op (.load 1 0),
     .op (.const 2 (.rational (unitDenRat (2 ^ w - 1) hm))),
     .op (.alu .sub 2 ![2, 2]),
     .op (.alu .add 1 ![1, 2]),
     .op (.store 0 1),
     .halt 0]
  else []

example : ComputableInTime encReal encReal (fun x : ℝ => x) (fun _ _ => 6)
    (fun _ w => 3 ≤ w) := by
  refine ⟨3, boundedLiteralFamily, ⟨6, fun w => ?_⟩, fun w => ?_, fun x _ => ⟨?_, x, rfl, ?_⟩⟩
  · unfold boundedLiteralFamily
    split_ifs <;> simp
  · intro instr hinstr
    unfold boundedLiteralFamily at hinstr
    split_ifs at hinstr with hw
    · have hpow : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hinstr
      rcases hinstr with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · change (1 : ℕ) < 2 ^ w ∧ 2 ^ w - 1 < 2 ^ w
        omega
      · trivial
      · trivial
      · trivial
      · trivial
    · simp at hinstr
  · exact InputFits.exists_ge (encReal.encode x) 3
  · intro w hw hfit mem hmem
    have hpow : 2 ^ 3 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    have hm : 0 < 2 ^ w - 1 := by omega
    have hcell0 : mem 0 = .inr x := by
      have := hmem.mem_eq_getElem (i := 0) (by simp)
      simpa using this
    let q : ℚ := unitDenRat (2 ^ w - 1) hm
    let qr : ℝ := (q.num : ℝ) / (q.den : ℝ)
    let s0 : State real 3 := ⟨0, Data.init (.inl 0) mem⟩
    let d1 := s0.data.set 1 (.inr x)
    let d2 := d1.set 2 (.inr qr)
    let d3 := d2.set 2 (.inr 0)
    let d4 := d3.set 1 (.inr x)
    let d5 := d4.write 0 (.inr x)
    have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hs1 : Next w (boundedLiteralFamily w) s0 ⟨1, d1⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, s0, d1, Op.eval, Outcome.continue, real, model,
        address, Data.init, Data.move, admissible, hcell0, show 0 < 2 ^ w by omega,
        show 1 < 2 ^ w by omega]
    have hs2 : Next w (boundedLiteralFamily w) ⟨1, d1⟩ ⟨2, d2⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, d2, Op.eval, Outcome.continue, real, model,
        constant, Data.put, admissible, q, qr, hqden, show 1 < 2 ^ w by omega,
        show 2 < 2 ^ w by omega]
    have hs3 : Next w (boundedLiteralFamily w) ⟨2, d2⟩ ⟨3, d3⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, d1, d2, d3, Op.eval, Outcome.continue, real,
        model, evalOp, Data.put, Data.set, admissible, Fin.forall_fin_two, Function.comp_def,
        sub_self, show 2 < 2 ^ w by omega, show 3 < 2 ^ w by omega]
    have hs4 : Next w (boundedLiteralFamily w) ⟨3, d3⟩ ⟨4, d4⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, d1, d2, d3, d4, Op.eval, Outcome.continue,
        real, model, evalOp, Data.put, Data.set, admissible, Fin.forall_fin_two, Function.comp_def,
        add_zero, show 3 < 2 ^ w by omega, show 4 < 2 ^ w by omega]
    have hs5 : Next w (boundedLiteralFamily w) ⟨4, d4⟩ ⟨5, d5⟩ := by
      simp! [Next, step, boundedLiteralFamily, hw, s0, d1, d2, d3, d4, d5, Op.eval,
        Outcome.continue, real, model, address, Data.init, Data.set, admissible,
        show 0 < 2 ^ w by omega, show 4 < 2 ^ w by omega, show 5 < 2 ^ w by omega]
    have hhalt : step w (boundedLiteralFamily w) ⟨5, d5⟩ = .halt (.inl 0) := by
      simp! [step, boundedLiteralFamily, hw, s0, d1, d2, d3, d4, d5, Data.write, Data.set,
        Data.init, real, model, admissible, show 0 < 2 ^ w by omega, show 5 < 2 ^ w by omega]
    have hruns : Runs w (boundedLiteralFamily w) s0 ⟨5, d5⟩ 5 :=
      ((((Relation.RelatesInSteps.single hs5).head _ _ _ _ hs4).head _ _ _ _ hs3).head
        _ _ _ _ hs2).head _ _ _ _ hs1
    refine ⟨6, executesSlice_of_runs hruns hhalt (by omega)
      (by simpa using (show 1 ≤ 2 ^ w by omega)) ?_ (by simp [admissible]), le_rfl⟩
    rw [encField_encode, outputsSlice_cons]
    exact ⟨by simp [d5, Data.write], by simp⟩

example (w : ℕ) :
    let q : ℚ := unitDenRat (2 ^ w) (Nat.two_pow_pos w)
    q.den = 2 ^ w ∧
      ¬ ProgramLiteralsFit (r := 2) w
          ([.op (.const 1 (.rational q)), .halt 0] : Program real 2) := by
  refine ⟨rfl, ?_⟩
  apply not_programLiteralsFit_of_den_ge (d := 1) (q := unitDenRat (2 ^ w) (Nat.two_pow_pos w))
  · simp
  · exact le_rfl

/-! ## Unwritten memory beyond the input cannot realize `O(1)` quadratic `List.replicate` -/

private theorem mem_diff_of_step {r w : ℕ} {p : Program real r} {s u : State real r}
    (h : Next w p s u) :
    ∃ a : ℕ, ∀ j, j ≠ a → u.data.mem j = s.data.mem j := by
  change step w p s = .next u at h
  cases hp : p[s.pc]? with
  | none =>
    simp only [step, hp] at h
    split_ifs at h
  | some instr =>
    cases instr with
    | jump target =>
      simp only [step, hp, Outcome.continue] at h
      split_ifs at h
      cases h
      exact ⟨0, fun _ _ => rfl⟩
    | branch c target =>
      cases hc : c.eval w s.data with
      | none =>
        simp only [step, hp, hc] at h
        split_ifs at h
      | some b =>
        simp only [step, hp, hc, Outcome.continue] at h
        split_ifs at h <;>
        · cases h
          exact ⟨0, fun _ _ => rfl⟩
    | halt i =>
      simp only [step, hp] at h
      split_ifs at h
    | op o =>
      cases ho : o.eval w s.data with
      | none =>
        simp only [step, hp, ho] at h
        split_ifs at h
      | some d' =>
        simp only [step, hp, ho, Outcome.continue] at h
        split_ifs at h
        cases h
        cases o with
        | const dst c =>
          simp only [Op.eval, Option.bind_eq_some_iff, Data.put] at ho
          obtain ⟨_, _, hput⟩ := ho
          split_ifs at hput
          cases hput
          exact ⟨0, fun _ _ => rfl⟩
        | copy dst src =>
          simp only [Op.eval, Data.move] at ho
          split_ifs at ho
          cases ho
          exact ⟨0, fun _ _ => rfl⟩
        | alu f dst args =>
          simp only [Op.eval, Option.bind_eq_some_iff, Data.put] at ho
          obtain ⟨_, _, hput⟩ := ho
          split_ifs at hput
          cases hput
          exact ⟨0, fun _ _ => rfl⟩
        | load dst addr =>
          simp only [Op.eval, Option.bind_eq_some_iff, Data.move] at ho
          obtain ⟨_, _, hmv⟩ := ho
          split_ifs at hmv
          cases hmv
          exact ⟨0, fun _ _ => rfl⟩
        | store addr src =>
          simp only [Op.eval, Option.bind_eq_some_iff] at ho
          obtain ⟨a, _, hst⟩ := ho
          split_ifs at hst
          cases hst
          refine ⟨a, fun j hj => ?_⟩
          exact Function.update_of_ne hj _ _

private theorem written_finset_of_runs {r w : ℕ} {p : Program real r}
    {s t : State real r} {m : ℕ} (hr : Runs w p s t m) :
    ∃ S : Finset ℕ, S.card ≤ m ∧ ∀ j, j ∉ S → t.data.mem j = s.data.mem j := by
  induction hr using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact ⟨∅, Nat.zero_le _, fun _ _ => rfl⟩
  | hhead hstep _ ih =>
    obtain ⟨a, ha⟩ := mem_diff_of_step hstep
    obtain ⟨S, hcard, hS⟩ := ih
    refine ⟨insert a S, (Finset.card_insert_le a S).trans (Nat.succ_le_succ hcard), fun j hj => ?_⟩
    rw [Finset.mem_insert, not_or] at hj
    exact (hS j hj.2).trans (ha j hj.1)

example : ¬ RealComputableInO (fun l : List ℝ => List.replicate (l.length ^ 2) false)
    (fun _ => 1) := by
  rintro ⟨k, _, time, ⟨r, p, hp⟩, c, _, hbound⟩
  let B := c * 2
  let N := B + 2
  let l : List ℝ := List.replicate N 0
  let inp : List real.Value := (encList encReal).encode l
  have hinp_len : inp.length = N + 1 := by
    have := encList_size_of_fixedLength encReal (fun _ => encField_size _) l
    simpa only [ValueEncoding.size, List.length_replicate, mul_one, inp, l] using this
  obtain ⟨⟨w, hw, hfit⟩, b, hb, hrun⟩ := hp l trivial
  subst hb
  let mem : ℕ → real.Value := fun i => inp.getD i (.inr 0)
  obtain ⟨n, hexec, hn⟩ := hrun w hw hfit mem (InitialMemory.padField w inp 0)
  have htime : time l w ≤ B := hbound l w trivial hw hfit
  have hnB : n ≤ B := hn.trans htime
  obtain ⟨t, m, _, ptr, hruns, _, rfl, _, hout, _⟩ := hexec
  obtain ⟨S, hScard, hS⟩ := written_finset_of_runs hruns
  let Bad : Finset ℕ := Finset.range inp.length ∪ S
  have hBad_card : Bad.card ≤ inp.length + m :=
    (Finset.card_union_le _ _).trans
      (by rw [Finset.card_range]; exact Nat.add_le_add_left hScard _)
  have hlen_l : l.length = N := List.length_replicate
  change OutputsSlice t.data.mem ptr
    ((encList encRealBool).encode (List.replicate (l.length ^ 2) false)) at hout
  rw [encList_encode] at hout
  obtain ⟨_, htail⟩ := outputsSlice_cons.mp hout
  let emb : ℕ ↪ ℕ := ⟨fun i => ptr + 1 + i, fun i₁ i₂ h => by dsimp only at h; omega⟩
  have hsub : (Finset.range (N ^ 2)).map emb ⊆ Bad := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hi' : i < N ^ 2 := Finset.mem_range.mp hi
    have hflat :
        (List.replicate (l.length ^ 2) false).flatMap encRealBool.encode =
          List.replicate (N ^ 2) (.inl 0) := by
      rw [hlen_l]
      have hbool : encRealBool.encode false = [.inl 0] := by simp
      induction N ^ 2 with
      | zero => rfl
      | succ d ih =>
        simp only [List.replicate_succ, List.flatMap_cons, hbool, ih, List.singleton_append]
    have hcell : t.data.mem (ptr + 1 + i) = .inl 0 := by
      have h1 := htail i (by rw [hflat, List.length_replicate]; exact hi')
      simpa only [hflat, List.getElem_replicate] using h1
    by_contra hnot
    rw [Finset.mem_union, Finset.mem_range, not_or, not_lt] at hnot
    change inp.length ≤ ptr + 1 + i ∧ ptr + 1 + i ∉ S at hnot
    have hinit : t.data.mem (ptr + 1 + i) = .inr 0 := by
      rw [hS _ hnot.2]
      simp only [Data.init, mem, List.getD_eq_getElem?_getD, List.getElem?_eq_none hnot.1,
        Option.getD_none]
    rw [hcell] at hinit
    cases hinit
  have hcard_map : N ^ 2 ≤ Bad.card := by
    simpa only [Finset.card_map, Finset.card_range] using Finset.card_le_card hsub
  have hcontra : (B + 2) ^ 2 ≤ (B + 3) + m := by
    simpa only [hinp_len, N] using hcard_map.trans hBad_card
  have hmB : m < B := by omega
  nlinarith

/-! ## Unbounded real floor cannot satisfy `RealComputableInO` at constant cell size -/

private inductive SymVal where
  | word (n : ℕ)
  | field (num den : Polynomial ℝ)

private def SymVal.Realizes (x : ℝ) : SymVal → real.Value → Prop
  | .word n, v => v = .inl n
  | .field P Q, v => Q.eval x ≠ 0 ∧ v = .inr (P.eval x / Q.eval x)

private structure SymData (r : ℕ) where
  regs : Fin r → SymVal
  mem : ℕ → SymVal

private structure SymState (r : ℕ) where
  pc : ℕ
  data : SymData r

private def SymData.Realizes {r : ℕ} (x : ℝ) (sd : SymData r) (d : Data real r) : Prop :=
  (∀ i, (sd.regs i).Realizes x (d.regs i)) ∧ ∀ a, (sd.mem a).Realizes x (d.mem a)

private theorem SymData.Realizes.set {r : ℕ} {x : ℝ} {sd : SymData r} {d : Data real r}
    (h : sd.Realizes x d) (i : Fin r) {sv : SymVal} {v : real.Value} (hsv : sv.Realizes x v) :
    (⟨Function.update sd.regs i sv, sd.mem⟩ : SymData r).Realizes x (d.set i v) := by
  refine ⟨fun j => ?_, h.2⟩
  by_cases hj : j = i
  · subst hj; simpa only [Data.set, Function.update_self] using hsv
  · simpa only [Data.set, Function.update_of_ne hj] using h.1 j

private theorem SymData.Realizes.write {r : ℕ} {x : ℝ} {sd : SymData r} {d : Data real r}
    (h : sd.Realizes x d) (a : ℕ) {sv : SymVal} {v : real.Value} (hsv : sv.Realizes x v) :
    (⟨sd.regs, Function.update sd.mem a sv⟩ : SymData r).Realizes x (d.write a v) := by
  refine ⟨h.1, fun b => ?_⟩
  by_cases hb : b = a
  · subst hb; simpa only [Data.write, Function.update_self] using hsv
  · simpa only [Data.write, Function.update_of_ne hb] using h.2 b

private noncomputable def symAlu :
    (op : Operation) → (Fin op.arity → SymVal) → Option SymVal
  | .wordAdd, xs => match xs 0, xs 1 with
    | .word a, .word b => some (.word (a + b))
    | _, _ => none
  | .wordSub, xs => match xs 0, xs 1 with
    | .word a, .word b => if b ≤ a then some (.word (a - b)) else none
    | _, _ => none
  | .wordMul, xs => match xs 0, xs 1 with
    | .word a, .word b => some (.word (a * b))
    | _, _ => none
  | .wordDiv, xs => match xs 0, xs 1 with
    | .word a, .word b => if b = 0 then none else some (.word (a / b))
    | _, _ => none
  | .wordMod, xs => match xs 0, xs 1 with
    | .word a, .word b => if b = 0 then none else some (.word (a % b))
    | _, _ => none
  | .add, xs => match xs 0, xs 1 with
    | .field P1 Q1, .field P2 Q2 => some (.field (P1 * Q2 + P2 * Q1) (Q1 * Q2))
    | _, _ => none
  | .sub, xs => match xs 0, xs 1 with
    | .field P1 Q1, .field P2 Q2 => some (.field (P1 * Q2 - P2 * Q1) (Q1 * Q2))
    | _, _ => none
  | .mul, xs => match xs 0, xs 1 with
    | .field P1 Q1, .field P2 Q2 => some (.field (P1 * P2) (Q1 * Q2))
    | _, _ => none
  | .div, xs => match xs 0, xs 1 with
    | .field P1 Q1, .field P2 Q2 => some (.field (P1 * Q2) (Q1 * P2))
    | _, _ => none
  | .neg, xs => match xs 0 with
    | .field P1 Q1 => some (.field (-P1) Q1)
    | _ => none
  | .toField, xs => match xs 0 with
    | .word a => some (.field (Polynomial.C (a : ℝ)) 1)
    | _ => none

private noncomputable def symEvalOp {r : ℕ} : Op real r → SymData r → Option (SymData r)
  | .const dst c, sd =>
    let sv := match c with
      | .word n => SymVal.word n
      | .rational q => SymVal.field (Polynomial.C (q : ℝ)) 1
    some ⟨Function.update sd.regs dst sv, sd.mem⟩
  | .copy dst src, sd => some ⟨Function.update sd.regs dst (sd.regs src), sd.mem⟩
  | .alu op dst args, sd =>
    (symAlu op (sd.regs ∘ args)).map fun sv => ⟨Function.update sd.regs dst sv, sd.mem⟩
  | .load dst addr, sd =>
    match sd.regs addr with
    | .word a => some ⟨Function.update sd.regs dst (sd.mem a), sd.mem⟩
    | .field _ _ => none
  | .store addr src, sd =>
    match sd.regs addr with
    | .word a => some ⟨sd.regs, Function.update sd.mem a (sd.regs src)⟩
    | .field _ _ => none

private theorem symAlu_sound {x : ℝ} {op : Operation}
    {sxs : Fin op.arity → SymVal} {xs : Fin op.arity → real.Value} {v : real.Value}
    (hxs : ∀ i, (sxs i).Realizes x (xs i)) (hev : evalOp op xs = some v) :
    ∃ sv, symAlu op sxs = some sv ∧ sv.Realizes x v := by
  cases op <;> simp only [evalOp, symAlu] at hev ⊢
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev; simp only [Option.some.injEq] at hev; exact ⟨_, rfl, hev.symm⟩
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev
      dsimp only [evalOp, symAlu] at hev ⊢
      split_ifs at hev ⊢
      simp only [Option.some.injEq] at hev; exact ⟨_, rfl, hev.symm⟩
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev; simp only [Option.some.injEq] at hev; exact ⟨_, rfl, hev.symm⟩
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev
      dsimp only [evalOp, symAlu] at hev ⊢
      split_ifs at hev ⊢
      simp only [Option.some.injEq] at hev; exact ⟨_, rfl, hev.symm⟩
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev
      dsimp only [evalOp, symAlu] at hev ⊢
      split_ifs at hev ⊢
      simp only [Option.some.injEq] at hev; exact ⟨_, rfl, hev.symm⟩
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨hq0, h0⟩ := h0; obtain ⟨hq1, h1⟩ := h1; rw [h0, h1] at hev
      simp only [Option.some.injEq] at hev
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Polynomial.eval_mul]; exact mul_ne_zero hq0 hq1
      · rw [← hev, div_add_div _ _ hq0 hq1]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Sum.inr.injEq]
        ring
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨hq0, h0⟩ := h0; obtain ⟨hq1, h1⟩ := h1; rw [h0, h1] at hev
      simp only [Option.some.injEq] at hev
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Polynomial.eval_mul]; exact mul_ne_zero hq0 hq1
      · rw [← hev, div_sub_div _ _ hq0 hq1]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Sum.inr.injEq]
        ring
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · obtain ⟨hq0, h0⟩ := h0; obtain ⟨hq1, h1⟩ := h1; rw [h0, h1] at hev
      simp only [Option.some.injEq] at hev
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Polynomial.eval_mul]; exact mul_ne_zero hq0 hq1
      · rw [← hev]; simp only [Polynomial.eval_mul, div_mul_div_comm]
  · generalize hs0 : sxs 0 = sv0; generalize hs1 : sxs 1 = sv1
    have h0 := hs0 ▸ hxs 0; have h1 := hs1 ▸ hxs 1
    cases sv0 <;> cases sv1 <;> simp only [SymVal.Realizes] at h0 h1
    · rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h1⟩ := h1; rw [h0, h1] at hev; simp at hev
    · obtain ⟨_, h0⟩ := h0; rw [h0, h1] at hev; simp at hev
    · next P0 Q0 P1 Q1 =>
      obtain ⟨hq0, h0⟩ := h0; obtain ⟨hq1, h1⟩ := h1; rw [h0, h1] at hev
      dsimp only at hev
      split_ifs at hev with hdiv0
      have hp1 : P1.eval x ≠ 0 := fun hp => hdiv0 (by simp [hp])
      simp only [Option.some.injEq] at hev
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Polynomial.eval_mul]; exact mul_ne_zero hq0 hp1
      · rw [← hev]; simp only [Polynomial.eval_mul, div_div_div_eq]
  · generalize hs0 : sxs 0 = sv0
    have h0 := hs0 ▸ hxs 0
    cases sv0 <;> simp only [SymVal.Realizes] at h0
    · rw [h0] at hev; simp at hev
    · obtain ⟨hq0, h0⟩ := h0; rw [h0] at hev
      simp only [Option.some.injEq] at hev
      refine ⟨_, rfl, hq0, ?_⟩
      rw [← hev]; simp only [Polynomial.eval_neg, neg_div]
  · generalize hs0 : sxs 0 = sv0
    have h0 := hs0 ▸ hxs 0
    cases sv0 <;> simp only [SymVal.Realizes] at h0
    · rw [h0] at hev
      simp only [Option.some.injEq] at hev
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [Polynomial.eval_one]; exact one_ne_zero
      · rw [← hev]; simp only [Polynomial.eval_C, Polynomial.eval_one, div_one]
    · obtain ⟨_, h0⟩ := h0; rw [h0] at hev; simp at hev

private theorem symEvalOp_sound {r w : ℕ} {x : ℝ} {o : Op real r}
    {sd : SymData r} {d d' : Data real r}
    (hdata : sd.Realizes x d) (hev : o.eval w d = some d') :
    ∃ sd', symEvalOp o sd = some sd' ∧ sd'.Realizes x d' := by
  cases o with
  | const dst c =>
    simp only [Op.eval, Option.bind_eq_some_iff, Data.put] at hev
    obtain ⟨v, hc, hput⟩ := hev
    split_ifs at hput
    cases hput
    cases c with
    | word n =>
      simp only [constant, Option.some.injEq] at hc
      subst hc
      exact ⟨_, rfl, hdata.set dst rfl⟩
    | rational q =>
      have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      simp only [constant, hqden, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      refine ⟨_, rfl, hdata.set dst ⟨by rw [Polynomial.eval_one]; exact one_ne_zero, ?_⟩⟩
      simp only [Polynomial.eval_C, Polynomial.eval_one, div_one, Rat.cast_def]
  | copy dst src =>
    simp only [Op.eval, Data.move] at hev
    split_ifs at hev
    cases hev
    exact ⟨_, rfl, hdata.set dst (hdata.1 src)⟩
  | alu op dst args =>
    simp only [Op.eval, Option.bind_eq_some_iff, Data.put] at hev
    obtain ⟨v, halu, hput⟩ := hev
    split_ifs at hput
    cases hput
    simp only [real, model] at halu
    split_ifs at halu
    obtain ⟨sv, hsv, hrv⟩ := symAlu_sound (fun i => hdata.1 (args i)) halu
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨sv, hsv, rfl⟩, hdata.set dst hrv⟩
  | load dst addr =>
    simp only [Op.eval, Option.bind_eq_some_iff, Data.move] at hev
    obtain ⟨p, haddr, hmv⟩ := hev
    split_ifs at hmv
    cases hmv
    simp only [symEvalOp]
    generalize hsa : sd.regs addr = sva
    have ha := hsa ▸ hdata.1 addr
    cases sva with
    | field P Q =>
      obtain ⟨_, hreg⟩ := ha
      rw [hreg] at haddr
      simp [address] at haddr
    | word a =>
      rw [ha] at haddr
      simp only [address] at haddr
      split_ifs at haddr
      simp only [Option.some.injEq] at haddr
      subst haddr
      exact ⟨_, rfl, hdata.set dst (hdata.2 a)⟩
  | store addr src =>
    simp only [Op.eval, Option.bind_eq_some_iff] at hev
    obtain ⟨p, haddr, hst⟩ := hev
    split_ifs at hst
    cases hst
    simp only [symEvalOp]
    generalize hsa : sd.regs addr = sva
    have ha := hsa ▸ hdata.1 addr
    cases sva with
    | field P Q =>
      obtain ⟨_, hreg⟩ := ha
      rw [hreg] at haddr
      simp [address] at haddr
    | word a =>
      rw [ha] at haddr
      simp only [address] at haddr
      split_ifs at haddr
      simp only [Option.some.injEq] at haddr
      subst haddr
      exact ⟨_, rfl, hdata.write a (hdata.1 src)⟩

private noncomputable def symHaltLeaf {r : ℕ} (p : Program real r) (ss : SymState r) :
    List (Polynomial ℝ × Polynomial ℝ) :=
  match p[ss.pc]? with
  | some (.halt i) =>
    match ss.data.regs i with
    | .word ptr =>
      match ss.data.mem ptr with
      | .field P Q => [(P, Q)]
      | .word _ => []
    | .field _ _ => []
  | _ => []

private noncomputable def symLeaves {r : ℕ} (p : Program real r) :
    ℕ → SymState r → List (Polynomial ℝ × Polynomial ℝ)
  | 0, ss => symHaltLeaf p ss
  | fuel + 1, ss =>
    symHaltLeaf p ss ++
      match p[ss.pc]? with
      | some (.op o) =>
        match symEvalOp o ss.data with
        | some sd' => symLeaves p fuel ⟨ss.pc + 1, sd'⟩
        | none => []
      | some (.jump target) => symLeaves p fuel ⟨target, ss.data⟩
      | some (.branch _ target) =>
        symLeaves p fuel ⟨target, ss.data⟩ ++ symLeaves p fuel ⟨ss.pc + 1, ss.data⟩
      | _ => []

private theorem symHaltLeaf_sound {r w : ℕ} {p : Program real r}
    {s : State real r} {ss : SymState r} {x y : ℝ} {ptr : ℕ}
    (hpc : ss.pc = s.pc) (hdata : ss.data.Realizes x s.data)
    (hhalt : step w p s = .halt (.inl ptr)) (hout : s.data.mem ptr = .inr y) :
    ∃ pq ∈ symHaltLeaf p ss, pq.2.eval x ≠ 0 ∧ y = pq.1.eval x / pq.2.eval x := by
  cases hp : p[s.pc]? with
  | none =>
    simp only [step, hp] at hhalt
    split_ifs at hhalt
  | some instr =>
    cases instr with
    | op o =>
      cases ho : o.eval w s.data <;>
        (simp only [step, hp, ho, Outcome.continue] at hhalt; split_ifs at hhalt)
    | jump target =>
      simp only [step, hp, Outcome.continue] at hhalt
      split_ifs at hhalt
    | branch c target =>
      cases hc : c.eval w s.data <;>
        (simp only [step, hp, hc, Outcome.continue] at hhalt; split_ifs at hhalt)
    | halt i =>
      simp only [step, hp] at hhalt
      split_ifs at hhalt
      simp only [Outcome.halt.injEq] at hhalt
      unfold symHaltLeaf
      rw [hpc, hp]
      generalize hsr : ss.data.regs i = svr
      have hr := hsr ▸ hdata.1 i
      cases svr with
      | field _ _ =>
        obtain ⟨_, hr⟩ := hr
        rw [hhalt] at hr
        cases hr
      | word ptr' =>
        simp only [SymVal.Realizes, hhalt, Sum.inl.injEq] at hr
        subst hr
        generalize hsm : ss.data.mem ptr = svm
        have hm := hsm ▸ hdata.2 ptr
        cases svm with
        | word n =>
          simp only [SymVal.Realizes] at hm
          rw [hout] at hm
          cases hm
        | field P Q =>
          obtain ⟨hq, hm⟩ := hm
          rw [hout, Sum.inr.injEq] at hm
          exact ⟨(P, Q), by simp [hsr, hsm], hq, hm⟩

private theorem symLeaves_sound {r w m fuel : ℕ} {p : Program real r}
    {s t : State real r} {ss : SymState r} {x y : ℝ} {ptr : ℕ}
    (hruns : Runs w p s t m) (hm : m ≤ fuel)
    (hpc : ss.pc = s.pc) (hdata : ss.data.Realizes x s.data)
    (hhalt : step w p t = .halt (.inl ptr)) (hout : t.data.mem ptr = .inr y) :
    ∃ pq ∈ symLeaves p fuel ss, pq.2.eval x ≠ 0 ∧ y = pq.1.eval x / pq.2.eval x := by
  induction hruns using Relation.RelatesInSteps.head_induction_on generalizing fuel ss with
  | hrefl =>
    obtain ⟨pq, hpq, h⟩ := symHaltLeaf_sound hpc hdata hhalt hout
    cases fuel with
    | zero => exact ⟨pq, hpq, h⟩
    | succ fuel' => exact ⟨pq, List.mem_append_left _ hpq, h⟩
  | @hhead s u m' hstep _ ih =>
    obtain ⟨fuel', rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hm' : m' ≤ fuel' := by omega
    have hstep' : step w p s = .next u := hstep
    cases hp : p[s.pc]? with
    | none =>
      simp only [step, hp] at hstep'
      split_ifs at hstep'
    | some instr =>
      cases instr with
      | halt i =>
        simp only [step, hp] at hstep'
        split_ifs at hstep'
      | jump target =>
        simp only [step, hp, Outcome.continue] at hstep'
        split_ifs at hstep'
        cases hstep'
        obtain ⟨pq, hpq, h⟩ := ih (ss := ⟨target, ss.data⟩) hm' rfl hdata
        refine ⟨pq, List.mem_append_right _ ?_, h⟩
        simpa only [hpc, hp] using hpq
      | branch c target =>
        cases hc : c.eval w s.data with
        | none =>
          simp only [step, hp, hc] at hstep'
          split_ifs at hstep'
        | some b =>
          cases b with
          | true =>
            simp only [step, hp, hc, Outcome.continue, ↓reduceIte] at hstep'
            split_ifs at hstep'
            cases hstep'
            obtain ⟨pq, hpq, h⟩ := ih (ss := ⟨target, ss.data⟩) hm' rfl hdata
            refine ⟨pq, List.mem_append_right _ ?_, h⟩
            simp only [hpc, hp]
            exact List.mem_append_left _ hpq
          | false =>
            simp only [step, hp, hc, Outcome.continue, Bool.false_eq_true, ↓reduceIte] at hstep'
            split_ifs at hstep'
            cases hstep'
            obtain ⟨pq, hpq, h⟩ := ih (ss := ⟨s.pc + 1, ss.data⟩) hm' rfl hdata
            refine ⟨pq, List.mem_append_right _ ?_, h⟩
            simp only [hpc, hp]
            exact List.mem_append_right _ hpq
      | op o =>
        cases ho : o.eval w s.data with
        | none =>
          simp only [step, hp, ho] at hstep'
          split_ifs at hstep'
        | some d' =>
          simp only [step, hp, ho, Outcome.continue] at hstep'
          split_ifs at hstep'
          cases hstep'
          obtain ⟨sd', hsd', hrd'⟩ := symEvalOp_sound hdata ho
          obtain ⟨pq, hpq, h⟩ := ih (ss := ⟨ss.pc + 1, sd'⟩) hm' (by rw [hpc]) hrd'
          refine ⟨pq, List.mem_append_right _ ?_, h⟩
          simpa only [hpc, hp, hsd'] using hpq

private noncomputable def floorSample (m j : ℕ) : ℝ :=
  (m : ℝ) + 1 / ((j : ℝ) + 2)

private theorem floorSample_inj (m : ℕ) : Function.Injective (floorSample m) := by
  intro j₁ j₂ h
  simp only [floorSample, add_right_inj, one_div, inv_inj] at h
  have h' : ((j₁ : ℝ) + 2) = (j₂ : ℝ) + 2 := h
  exact Nat.cast_injective (add_right_cancel h')

private theorem floor_abs_floorSample (m j : ℕ) :
    ⌊|floorSample m j|⌋₊ = m := by
  have hden0 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hden1 : (1 : ℝ) < (j : ℝ) + 2 := by linarith
  have hfrac_pos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  have hfrac_lt : 1 / ((j : ℝ) + 2) < 1 := (div_lt_one hden0).mpr hden1
  have hnonneg : 0 ≤ floorSample m j := by
    unfold floorSample; positivity
  rw [abs_of_nonneg hnonneg, Nat.floor_eq_iff hnonneg]
  unfold floorSample
  exact ⟨by linarith, by linarith⟩

example : ¬ RealComputableInO (fun x : ℝ => (⌊|x|⌋₊ : ℝ)) (fun _ => 1) := by
  rintro ⟨k, _, time, ⟨r, p, hp⟩, c, _, hbound⟩
  let B := c * 2
  let w₀ := Cslib.WordRAM.logWidth k 1
  have hfit_all (x : ℝ) : InputFits w₀ (encReal.encode x) := by
    refine ⟨?_, ?_⟩
    · rw [encField_encode, List.length_singleton]
      exact Nat.succ_le_of_lt (Nat.two_pow_pos w₀)
    · intro v hv
      simp only [encField_encode, List.mem_singleton] at hv
      subst hv
      rfl
  let initSym : SymState r :=
    ⟨0, ⟨fun _ => .word 0, fun i => if i = 0 then .field Polynomial.X 1 else .word 0⟩⟩
  let leaves := symLeaves p B initSym
  have hleaf (x : ℝ) :
      ∃ idx : Fin leaves.length,
        (leaves.get idx).2.eval x ≠ 0 ∧
          (⌊|x|⌋₊ : ℝ) = (leaves.get idx).1.eval x / (leaves.get idx).2.eval x := by
    obtain ⟨_, b, hb, hrun⟩ := hp x trivial
    subst hb
    let mem : ℕ → real.Value := fun i => (encReal.encode x).getD i (.inl 0)
    have hw₀ : Cslib.WordRAM.logWidth k (encReal.size x) ≤ w₀ := by simp [w₀]
    obtain ⟨n, hexec, hn⟩ := hrun w₀ hw₀ (hfit_all x) mem (InitialMemory.initList w₀ _)
    have hnB : n ≤ B := hn.trans (hbound x w₀ trivial hw₀ (hfit_all x))
    obtain ⟨t, m, v, ptr, hruns, hhalt, rfl, haddr, hout, _⟩ := hexec
    have hv_eq : v = .inl ptr := by
      cases v with
      | inr _ => simp [model, address] at haddr
      | inl ptr' =>
        simp only [model, address] at haddr
        split_ifs at haddr
        simp only [Option.some.injEq] at haddr
        exact congrArg Sum.inl haddr
    rw [hv_eq] at hhalt
    change OutputsSlice t.data.mem ptr (encReal.encode (⌊|x|⌋₊ : ℝ)) at hout
    rw [encField_encode] at hout
    have hout0 : t.data.mem ptr = .inr (⌊|x|⌋₊ : ℝ) := (outputsSlice_cons.mp hout).1
    have hreal : initSym.data.Realizes x (Data.init (.inl 0) mem) := by
      refine ⟨fun _ => rfl, fun a => ?_⟩
      by_cases ha : a = 0
      · subst ha
        simp only [initSym, ↓reduceIte, SymVal.Realizes, Polynomial.eval_one, ne_eq,
          one_ne_zero, not_false_eq_true, Polynomial.eval_X, div_one, true_and, Data.init, mem,
          encField_encode, List.getD_cons_zero]
      · have hge : ([.inr x] : List real.Value).length ≤ a := by
          simpa only [List.length_singleton] using Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha)
        simp only [initSym, ha, ↓reduceIte, SymVal.Realizes, Data.init, mem, encField_encode,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    obtain ⟨pq, hpq, hq, hy⟩ :=
      symLeaves_sound hruns (by omega : m ≤ B) rfl hreal hhalt hout0
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hpq
    exact ⟨idx, by rw [hidx]; exact hq, by rw [hidx]; exact hy⟩
  have hleaf_for_m (m : ℕ) :
      ∃ idx : Fin leaves.length,
        (leaves.get idx).2 ≠ 0 ∧
          (leaves.get idx).1 = Polynomial.C (m : ℝ) * (leaves.get idx).2 := by
    let g : ℕ → Fin leaves.length := fun j => (hleaf (floorSample m j)).choose
    have hg (j : ℕ) :
        (leaves.get (g j)).2.eval (floorSample m j) ≠ 0 ∧
          (⌊|floorSample m j|⌋₊ : ℝ) =
            (leaves.get (g j)).1.eval (floorSample m j) /
              (leaves.get (g j)).2.eval (floorSample m j) :=
      (hleaf (floorSample m j)).choose_spec
    obtain ⟨idx, hinf⟩ := Finite.exists_infinite_fiber g
    obtain ⟨⟨j₀, hj₀⟩⟩ := @Infinite.nonempty _ hinf
    have hj₀' : g j₀ = idx := hj₀
    have hq_ne : (leaves.get idx).2 ≠ 0 := by
      intro hzero
      have hqj₀ := (hg j₀).1
      rw [hj₀', hzero, Polynomial.eval_zero] at hqj₀
      exact hqj₀ rfl
    have hset_inf : Set.Infinite ((floorSample m) '' (g ⁻¹' {idx})) :=
      (Set.infinite_coe_iff.mp hinf).image (floorSample_inj m).injOn
    have hpoly_eq : (leaves.get idx).1 = Polynomial.C (m : ℝ) * (leaves.get idx).2 := by
      apply Polynomial.eq_of_infinite_eval_eq
      refine hset_inf.mono ?_
      rintro _ ⟨j, hj, rfl⟩
      have hj' : g j = idx := hj
      obtain ⟨hqj, hyj⟩ := hg j
      rw [hj'] at hqj hyj
      rw [floor_abs_floorSample] at hyj
      simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C]
      exact (div_eq_iff hqj).mp hyj.symm
    exact ⟨idx, hq_ne, hpoly_eq⟩
  let pick : ℕ → Fin leaves.length := fun m => (hleaf_for_m m).choose
  have hpick_spec (m : ℕ) :
      (leaves.get (pick m)).2 ≠ 0 ∧
        (leaves.get (pick m)).1 = Polynomial.C (m : ℝ) * (leaves.get (pick m)).2 :=
    (hleaf_for_m m).choose_spec
  obtain ⟨m₁, m₂, hne, hpick⟩ := Finite.exists_ne_map_eq_of_infinite pick
  obtain ⟨hq₁, hp₁⟩ := hpick_spec m₁
  obtain ⟨_, hp₂⟩ := hpick_spec m₂
  have heqC :
      Polynomial.C (m₁ : ℝ) * (leaves.get (pick m₁)).2 =
        Polynomial.C (m₂ : ℝ) * (leaves.get (pick m₁)).2 := by
    calc
      Polynomial.C (m₁ : ℝ) * (leaves.get (pick m₁)).2 = (leaves.get (pick m₁)).1 := hp₁.symm
      _ = (leaves.get (pick m₂)).1 := by rw [hpick]
      _ = Polynomial.C (m₂ : ℝ) * (leaves.get (pick m₂)).2 := hp₂
      _ = Polynomial.C (m₂ : ℝ) * (leaves.get (pick m₁)).2 := by rw [hpick]
  have hC : Polynomial.C (m₁ : ℝ) = Polynomial.C (m₂ : ℝ) := mul_right_cancel₀ hq₁ heqC
  have hreal_eq : (m₁ : ℝ) = (m₂ : ℝ) := by
    simpa only [Polynomial.eval_C] using congrArg (Polynomial.eval 0) hC
  exact hne (Nat.cast_injective hreal_eq)
