/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.Computability.WordRAM.Realization.RandomCost

/-!
# Runtime-bounded loops with private coins

`RealizesRand.iterate` realizes a runtime-bounded loop whose body is a memory client with private
coins. The loop is any family `loop d n a` satisfying the iteration equations
`loop d 0 a = pure a` and `loop d (n + 1) a = body (d, a) >>= loop d n`. The client need not be
rewritten into a canonical form: a recursive client such as `link methods (contractTimes n)`
satisfies these equations directly. The native code is the loop of `Realizes.iterateRuntime`
(`loopEmit`) around the body's emitter.

Every body run must satisfy the body's domain, and the body's time and `rand` budgets must stay
within the uniform per-iteration budgets `T` and `R`, at every state that the loop reaches with
positive probability. With `n` iterations the loop then takes `n * (T + 1)` units of time and at
most `n * R` `rand` calls on every path. Its law is the law of the loop's run.

The canonical loop is `randIterate body d n a`, the randomized `iterate`. With `iterationMax`,
the largest body time over the states reached before the cutoff, `RealizesRand.iterateMax` needs
no per-iteration budgets: its domain only asks for the body's domain at the reached states. A
guarded loop with a cutoff, `randWhile`, is the iteration of the guarded body for the whole
cutoff (`randWhile_eq_randIterate`), so it is certified by `iterateMax` and `branch`; its time
counts the cutoff rather than the iterations actually run.

## Main definitions

* `randIterate`, `randWhile`: runtime-bounded and guarded loops of clients with coins.
* `iterationMax`: the maximum of a grade over the states reached by the first iterations.

## Main results

* `RealizesRand.iterate`: one uniform body certificate realizes a runtime-bounded loop.
* `RealizesRand.iterateMax`: the same with canonical per-iteration budgets.
* `RealizesRand.iteratePotential`, `RealizesRand.iteratePotentialAt`: amortized loops, charged
  along potentials of the reached states.
* `iterationMax_le`, `mul_iterationMax_const`: bounds and constant grades.
* `randIterate_inv`: an iteration-indexed invariant of the reached states.
* `randIterate_congr`, `randWhile_eq_randIterate`: transport of loops.

The rule is original infrastructure over the existing native loop and `ExecRandLaw`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {δ σ : Type} {k l : ℕ}

namespace RealizesRand

/-- **Loops.** One uniform body certificate realizes a runtime-bounded loop, given by its
iteration equations. The visible domain asks for the body's domain and per-iteration budgets at
every supported state reached after fewer than `fuel` iterations. -/
theorem iterate (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    (hzero : ∀ d a, loop d 0 a = pure a)
    (hsucc : ∀ d n a, loop d (n + 1) a = body (d, a) >>= loop d n)
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    (T R : (δ × σ) × ℕ → Memory.State → ℕ)
    (h : RealizesRand .exact body (appendWords input output) output safe time calls) :
    RealizesRand .exact (fun ((d, a), fuel) => loop d fuel a)
      (((appendWords input output).prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
        (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => ∀ j < fuel, ∀ b s',
        (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (loop d j a) s).support →
          safe w (d, b) s' ∧ time (d, b) s' ≤ T ((d, a), fuel) s ∧
            calls (d, b) s' ≤ R ((d, a), fuel) s)
      (fun ((d, a), fuel) s => fuel * (T ((d, a), fuel) s + 1))
      (fun ((d, a), fuel) s => fuel * R ((d, a), fuel) s) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨l + n + 3, C + l + 5, loopEmit emit, ?_⟩
  intro r frontier src tmp hi hd hf hs
  let st : Fin l → Fin r := fun i => tmp (stateSlot i)
  let ctr := tmp (counterSlot l n)
  let zero := tmp (zeroSlot l n)
  let bt : Fin (l + n + 1) → Fin r := fun i => tmp (bodySlot i)
  let env : Fin k → Fin r := fun i => src ⟨i.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := loopEmit_instantiate emit he hi hd hf hs
  refine ⟨hnw, ?_⟩
  intro w ⟨⟨d₀, a₀⟩, fuel⟩ x hx hin hsafe hv
  let s₀ := memoryState frontier x
  let D := (Memory.spec w).toRandomized.withCoins
  let T₀ := T ((d₀, a₀), fuel) s₀
  let R₀ := R ((d₀, a₀), fuel) s₀
  let K := C * (T₀ + 1) + l + 5
  let Q : Data r → Prop := fun y => ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i
  let obs : Data r → (Fin l → ℕ) × Memory.State :=
    fun y => (fun i => y.regs (st i), memoryState frontier y)
  let F : σ × Memory.State → (Fin l → ℕ) × Memory.State := fun (b, s) => (output b, s)
  let Good : ℕ → σ → Memory.State → Prop := fun j a s => ∀ i < j, ∀ b s',
    (b, s') ∈ (D.run (loop d₀ i a) s).support →
      safe w (d₀, b) s' ∧ time (d₀, b) s' ≤ T₀ ∧ calls (d₀, b) s' ≤ R₀
  let I : ℕ → σ → Memory.State → Data r → Prop := fun j a s y =>
    y.Bounded w ∧ memoryState frontier y = s ∧ (∀ i, y.regs (env i) = input d₀ i) ∧
      (∀ i, y.regs (st i) = output a i) ∧ y.regs ctr = j ∧ y.regs zero = 0 ∧ Good j a s ∧
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s (loop d₀ j a) ∧ Q y
  have key : ∀ j a s y, I j a s y →
      ExecRandLaw w (.loop (.lt zero ctr) (loopBody emit frontier src tmp)) y Q (j * K + 2)
        (j * R₀) obs ((D.run (loop d₀ j a) s).map F) := by
    intro j
    induction j with
    | zero =>
      rintro a s y ⟨-, hym, -, hys, hyc, hyz, -, -, hyQ⟩
      have hexit : ¬(Cond.lt zero ctr).Holds y := by change ¬y.regs zero < y.regs ctr; omega
      refine ((ExecRandLaw.loop_exit (body := loopBody emit frontier src tmp) (P := Q) (f := obs)
        hexit hyQ).mono (fun _ h => h) (by simp) (Nat.zero_le _)).congr_law ?_
      rw [hzero, RandomizedSpec.run_pure, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext (funext hys) hym)
    | succ j ih =>
      rintro a s y ⟨hyb, hym, hye, hys, hyc, hyz, hgood, hyv, hyQ⟩
      have hself : (a, s) ∈ (D.run (loop d₀ 0 a) s).support := by
        simp [hzero]
      obtain ⟨hsafe₀, htime₀, hcalls₀⟩ := hgood 0 (Nat.succ_pos j) a s hself
      rw [hsucc] at hyv
      obtain ⟨hvB, hvL⟩ := StateTransitionSpec.DemonicValid.of_bind
        (show D.toSpec.DemonicValid s ((body (d₀, a)).bind (loop d₀ j)) from hyv)
      let ν := (D.run (body (d₀, a)) s).map F
      have hB := ((hrun w (d₀, a) y hyb (regs_comp_append_eq_appendWords input output hye hys)
        (hym ▸ hsafe₀) (hym ▸ hvB)).withBounded hyb).withSupport
      rw [hym] at hB
      -- The deterministic tail of an iteration: copy the result into the state words and count
      -- down.
      let P' : Data r → Prop := fun y' => y'.Bounded w ∧ (∀ i, y'.regs (env i) = input d₀ i) ∧
        y'.regs ctr = j ∧ y'.regs zero = 0 ∧ Q y' ∧ obs y' ∈ ν.support
      have hbody : ExecRandLaw w (loopBody emit frontier src tmp) y P'
          (C * (time (d₀, a) s + 1) + (l + 3)) (calls (d₀, a) s + 0) obs
          (ν.bind PMF.pure) := by
        refine ExecRandLaw.seq hB fun u ⟨⟨huf, hub⟩, husup⟩ => ?_
        obtain ⟨y', ht, htm, hts, htc, htz, htf⟩ := loopBody_tail frontier tmp hi hf w j hub hyc huf
        have hobs : obs y' =
            ((fun i : Fin l => u.regs (bt (Fin.castAdd (n + 1) i))), memoryState frontier u) :=
          Prod.ext (funext hts) htm
        rw [← hobs]
        exact ExecRandLaw.of_execWithin ht ⟨ht.bounded hub,
          fun i => (htf _ (hs _) fun _ => (hd _ _).symm).trans (hye i), htc, htz.trans hyz,
          fun i hif htmp => (htf i hif htmp).trans (hyQ i hif htmp), hobs ▸ husup⟩
      rw [PMF.bind_pure] at hbody
      have : Nonempty σ := ⟨a⟩
      let κ : (Fin l → ℕ) × Memory.State → PMF ((Fin l → ℕ) × Memory.State) := fun (v, s') =>
        (D.run (loop d₀ j (Function.invFun output v)) s').map F
      have hdecode : ∀ b, Function.invFun output (output b) = b :=
        Function.leftInverse_invFun output.injective
      have hcond : (Cond.lt zero ctr).Holds y := by change y.regs zero < y.regs ctr; omega
      refine ((ExecRandLaw.loop_iter (κ := κ) (Q := Q) (f := obs) (T₂ := j * K + 2)
        (R₂ := j * R₀) hcond hbody
        fun y' ⟨hy'b, hy'e, hy'c, hy'z, hy'Q, hy'sup⟩ => ?_).mono (fun _ h => h) ?_ ?_).congr_law
        ?_
      · obtain ⟨⟨b, s'⟩, hmem, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'sup
        obtain ⟨hbout, hbs⟩ := Prod.mk.inj hb
        obtain ⟨tr, hrunB⟩ := D.exists_clientRun_of_mem_support hvB hmem
        have hκ : κ (obs y') = (D.run (loop d₀ j b) s').map F := by
          change (D.run (loop d₀ j (Function.invFun output (fun i => y'.regs (st i))))
            (memoryState frontier y')).map F = _
          rw [← hbout, hdecode, ← hbs]
        rw [hκ]
        refine ih b s' y' ⟨hy'b, hbs.symm, hy'e, fun i => (congrFun hbout i).symm, hy'c, hy'z,
          fun i hi b' s'' hmem' => hgood (i + 1) (by omega) b' s'' ?_, hvL b s' tr hrunB, hy'Q⟩
        rw [hsucc, RandomizedSpec.run_bind, PMF.mem_support_bind_iff]
        exact ⟨(b, s'), hmem, hmem'⟩
      · have := Nat.mul_le_mul_left C (Nat.add_le_add_right htime₀ 1)
        change C * (time (d₀, a) s + 1) + (l + 3) +
          (j * (C * (T₀ + 1) + l + 5) + 2) + 2 ≤ (j + 1) * (C * (T₀ + 1) + l + 5) + 2
        rw [Nat.succ_mul]
        omega
      · rw [Nat.add_zero, Nat.succ_mul]; omega
      · change ((D.run (body (d₀, a)) s).map F).bind κ = (D.run (loop d₀ (j + 1) a) s).map F
        rw [PMF.bind_map, hsucc, RandomizedSpec.run_bind, PMF.map_bind]
        congr 1
        funext ⟨b, s'⟩
        simp only [Function.comp_apply, κ, F, hdecode]
  obtain ⟨x₁, x₂, z, h₁, h₂, h₃, hzb, hzm, hze, hzs, hzc, hzz, hzf⟩ :=
    loopEmit_entry input output hi hd hf hx hin
  have hloop := ExecRandLaw.seq_det h₁ (ExecRandLaw.seq_det h₂ (ExecRandLaw.seq_det h₃
    (key fuel a₀ s₀ z ⟨hzb, hzm, hze, hzs, hzc, hzz, hsafe, hv, hzf⟩)))
  refine hloop.mono (fun _ h => h) ?_ le_rfl
  change l + 1 + (1 + (1 + (fuel * (C * (T₀ + 1) + l + 5) + 2))) ≤
    (C + l + 5) * (fuel * (T₀ + 1) + 1)
  nlinarith [Nat.zero_le (fuel * T₀ * (l + 5))]

/-- **Amortized loops.** One uniform body certificate realizes a runtime-bounded loop whose
iterations are charged along potentials of the reached states: at every state `(b, s')` reached
after fewer than `fuel` iterations, the body's domain holds, and for every outcome `(b', s'')` of
the body from there its time plus the time potential `Φ` after it is at most `c` plus the
potential before it, and likewise its `rand` budget with the potential `Ψ` and `r`. On every path
the loop then takes `fuel * (c + 1) + Φ` units of time and at most `fuel * r + Ψ` `rand` calls,
with the potentials at the start. With zero potentials this is `RealizesRand.iterate` with the
per-iteration budgets `c` and `r`; a loop whose iterations share a total budget (a sample count
capped over all iterations, say) is charged that total once through `Ψ` or `Φ`. -/
theorem iteratePotential (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {loop : δ → ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    (hzero : ∀ d a, loop d 0 a = pure a)
    (hsucc : ∀ d n a, loop d (n + 1) a = body (d, a) >>= loop d n)
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    (Φ Ψ : δ × σ → Memory.State → ℕ) (T R : (δ × σ) × ℕ → Memory.State → ℕ)
    (h : RealizesRand .exact body (appendWords input output) output safe time calls) :
    RealizesRand .exact (fun ((d, a), fuel) => loop d fuel a)
      (((appendWords input output).prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
        (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ((d, a), fuel) s => ∀ j < fuel, ∀ b s',
        (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (loop d j a) s).support →
          safe w (d, b) s' ∧ ∀ b' s'',
            (b', s'') ∈ ((Memory.spec w).toRandomized.withCoins.run (body (d, b)) s').support →
              time (d, b) s' + Φ (d, b') s'' ≤ T ((d, a), fuel) s + Φ (d, b) s' ∧
                calls (d, b) s' + Ψ (d, b') s'' ≤ R ((d, a), fuel) s + Ψ (d, b) s')
      (fun ((d, a), fuel) s => fuel * (T ((d, a), fuel) s + 1) + Φ (d, a) s)
      (fun ((d, a), fuel) s => fuel * R ((d, a), fuel) s + Ψ (d, a) s) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨l + n + 3, C + l + 5, loopEmit emit, ?_⟩
  intro r frontier src tmp hi hd hf hs
  let st : Fin l → Fin r := fun i => tmp (stateSlot i)
  let ctr := tmp (counterSlot l n)
  let zero := tmp (zeroSlot l n)
  let bt : Fin (l + n + 1) → Fin r := fun i => tmp (bodySlot i)
  let env : Fin k → Fin r := fun i => src ⟨i.val, by omega⟩
  obtain ⟨hnw, hrun⟩ := loopEmit_instantiate emit he hi hd hf hs
  refine ⟨hnw, ?_⟩
  intro w ⟨⟨d₀, a₀⟩, fuel⟩ x hx hin hsafe hv
  let s₀ := memoryState frontier x
  let D := (Memory.spec w).toRandomized.withCoins
  let T₀ := T ((d₀, a₀), fuel) s₀
  let R₀ := R ((d₀, a₀), fuel) s₀
  let K := C * (T₀ + 1) + l + 5
  let Q : Data r → Prop := fun y => ∀ i, i ≠ frontier → (∀ j, tmp j ≠ i) → y.regs i = x.regs i
  let obs : Data r → (Fin l → ℕ) × Memory.State :=
    fun y => (fun i => y.regs (st i), memoryState frontier y)
  let F : σ × Memory.State → (Fin l → ℕ) × Memory.State := fun (b, s) => (output b, s)
  let Good : ℕ → σ → Memory.State → Prop := fun j a s => ∀ i < j, ∀ b s',
    (b, s') ∈ (D.run (loop d₀ i a) s).support →
      safe w (d₀, b) s' ∧ ∀ b' s'', (b', s'') ∈ (D.run (body (d₀, b)) s').support →
        time (d₀, b) s' + Φ (d₀, b') s'' ≤ T₀ + Φ (d₀, b) s' ∧
          calls (d₀, b) s' + Ψ (d₀, b') s'' ≤ R₀ + Ψ (d₀, b) s'
  let I : ℕ → σ → Memory.State → Data r → Prop := fun j a s y =>
    y.Bounded w ∧ memoryState frontier y = s ∧ (∀ i, y.regs (env i) = input d₀ i) ∧
      (∀ i, y.regs (st i) = output a i) ∧ y.regs ctr = j ∧ y.regs zero = 0 ∧ Good j a s ∧
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s (loop d₀ j a) ∧ Q y
  have key : ∀ j a s y, I j a s y →
      ExecRandLaw w (.loop (.lt zero ctr) (loopBody emit frontier src tmp)) y Q
        (j * K + C * Φ (d₀, a) s + 2) (j * R₀ + Ψ (d₀, a) s) obs
        ((D.run (loop d₀ j a) s).map F) := by
    intro j
    induction j with
    | zero =>
      rintro a s y ⟨-, hym, -, hys, hyc, hyz, -, -, hyQ⟩
      have hexit : ¬(Cond.lt zero ctr).Holds y := by change ¬y.regs zero < y.regs ctr; omega
      refine ((ExecRandLaw.loop_exit (body := loopBody emit frontier src tmp) (P := Q) (f := obs)
        hexit hyQ).mono (fun _ h => h) (by omega) (Nat.zero_le _)).congr_law ?_
      rw [hzero, RandomizedSpec.run_pure, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext (funext hys) hym)
    | succ j ih =>
      rintro a s y ⟨hyb, hym, hye, hys, hyc, hyz, hgood, hyv, hyQ⟩
      have hself : (a, s) ∈ (D.run (loop d₀ 0 a) s).support := by
        simp [hzero]
      obtain ⟨hsafe₀, hpot⟩ := hgood 0 (Nat.succ_pos j) a s hself
      obtain ⟨⟨b₀, s₀'⟩, hb₀⟩ := (D.run (body (d₀, a)) s).support_nonempty
      have htle : time (d₀, a) s ≤ T₀ + Φ (d₀, a) s := by
        have := (hpot b₀ s₀' hb₀).1
        omega
      have hcle : calls (d₀, a) s ≤ R₀ + Ψ (d₀, a) s := by
        have := (hpot b₀ s₀' hb₀).2
        omega
      rw [hsucc] at hyv
      obtain ⟨hvB, hvL⟩ := StateTransitionSpec.DemonicValid.of_bind
        (show D.toSpec.DemonicValid s ((body (d₀, a)).bind (loop d₀ j)) from hyv)
      let ν := (D.run (body (d₀, a)) s).map F
      have hB := ((hrun w (d₀, a) y hyb (regs_comp_append_eq_appendWords input output hye hys)
        (hym ▸ hsafe₀) (hym ▸ hvB)).withBounded hyb).withSupport
      rw [hym] at hB
      -- The deterministic tail of an iteration: copy the result into the state words and count
      -- down.
      let P' : Data r → Prop := fun y' => y'.Bounded w ∧ (∀ i, y'.regs (env i) = input d₀ i) ∧
        y'.regs ctr = j ∧ y'.regs zero = 0 ∧ Q y' ∧ obs y' ∈ ν.support
      have hbody : ExecRandLaw w (loopBody emit frontier src tmp) y P'
          (C * (time (d₀, a) s + 1) + (l + 3)) (calls (d₀, a) s + 0) obs
          (ν.bind PMF.pure) := by
        refine ExecRandLaw.seq hB fun u ⟨⟨huf, hub⟩, husup⟩ => ?_
        obtain ⟨y', ht, htm, hts, htc, htz, htf⟩ := loopBody_tail frontier tmp hi hf w j hub hyc huf
        have hobs : obs y' =
            ((fun i : Fin l => u.regs (bt (Fin.castAdd (n + 1) i))), memoryState frontier u) :=
          Prod.ext (funext hts) htm
        rw [← hobs]
        exact ExecRandLaw.of_execWithin ht ⟨ht.bounded hub,
          fun i => (htf _ (hs _) fun _ => (hd _ _).symm).trans (hye i), htc, htz.trans hyz,
          fun i hif htmp => (htf i hif htmp).trans (hyQ i hif htmp), hobs ▸ husup⟩
      rw [PMF.bind_pure] at hbody
      have : Nonempty σ := ⟨a⟩
      let κ : (Fin l → ℕ) × Memory.State → PMF ((Fin l → ℕ) × Memory.State) := fun (v, s') =>
        (D.run (loop d₀ j (Function.invFun output v)) s').map F
      have hdecode : ∀ b, Function.invFun output (output b) = b :=
        Function.leftInverse_invFun output.injective
      have hcond : (Cond.lt zero ctr).Holds y := by change y.regs zero < y.regs ctr; omega
      refine ((ExecRandLaw.loop_iter (κ := κ) (Q := Q) (f := obs)
        (T₂ := j * K + C * (T₀ + Φ (d₀, a) s - time (d₀, a) s) + 2)
        (R₂ := j * R₀ + (R₀ + Ψ (d₀, a) s - calls (d₀, a) s)) hcond hbody
        fun y' ⟨hy'b, hy'e, hy'c, hy'z, hy'Q, hy'sup⟩ => ?_).mono (fun _ h => h) ?_ ?_).congr_law
        ?_
      · obtain ⟨⟨b, s'⟩, hmem, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hy'sup
        obtain ⟨hbout, hbs⟩ := Prod.mk.inj hb
        obtain ⟨tr, hrunB⟩ := D.exists_clientRun_of_mem_support hvB hmem
        have hκ : κ (obs y') = (D.run (loop d₀ j b) s').map F := by
          change (D.run (loop d₀ j (Function.invFun output (fun i => y'.regs (st i))))
            (memoryState frontier y')).map F = _
          rw [← hbout, hdecode, ← hbs]
        rw [hκ]
        have hmore : ∀ i < j, ∀ b' s'', (b', s'') ∈ (D.run (loop d₀ i b) s').support →
            (b', s'') ∈ (D.run (loop d₀ (i + 1) a) s).support := fun i _ b' s'' hmem' => by
          rw [hsucc, RandomizedSpec.run_bind, PMF.mem_support_bind_iff]
          exact ⟨(b, s'), hmem, hmem'⟩
        obtain ⟨hpt, hpc⟩ := hpot b s' hmem
        refine (ih b s' y' ⟨hy'b, hbs.symm, hy'e, fun i => (congrFun hbout i).symm, hy'c, hy'z,
          fun i hi b' s'' hmem' => hgood (i + 1) (by omega) b' s'' (hmore i hi b' s'' hmem'),
          hvL b s' tr hrunB, hy'Q⟩).mono (fun _ h => h) ?_ ?_
        · have : Φ (d₀, b) s' ≤ T₀ + Φ (d₀, a) s - time (d₀, a) s := by omega
          have := Nat.mul_le_mul_left C this
          omega
        · omega
      · have hsplit : C * time (d₀, a) s + C * (T₀ + Φ (d₀, a) s - time (d₀, a) s) =
            C * T₀ + C * Φ (d₀, a) s := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' htle, Nat.mul_add]
        change C * (time (d₀, a) s + 1) + (l + 3) +
          (j * (C * (T₀ + 1) + l + 5) + C * (T₀ + Φ (d₀, a) s - time (d₀, a) s) + 2) + 2 ≤
            (j + 1) * (C * (T₀ + 1) + l + 5) + C * Φ (d₀, a) s + 2
        have hK : C * (T₀ + 1) = C * T₀ + C := Nat.mul_succ C T₀
        have ht : C * (time (d₀, a) s + 1) = C * time (d₀, a) s + C := Nat.mul_succ _ _
        rw [Nat.succ_mul]
        omega
      · rw [Nat.add_zero, Nat.succ_mul]; omega
      · change ((D.run (body (d₀, a)) s).map F).bind κ = (D.run (loop d₀ (j + 1) a) s).map F
        rw [PMF.bind_map, hsucc, RandomizedSpec.run_bind, PMF.map_bind]
        congr 1
        funext ⟨b, s'⟩
        simp only [Function.comp_apply, κ, F, hdecode]
  obtain ⟨x₁, x₂, z, h₁, h₂, h₃, hzb, hzm, hze, hzs, hzc, hzz, hzf⟩ :=
    loopEmit_entry input output hi hd hf hx hin
  have hloop := ExecRandLaw.seq_det h₁ (ExecRandLaw.seq_det h₂ (ExecRandLaw.seq_det h₃
    (key fuel a₀ s₀ z ⟨hzb, hzm, hze, hzs, hzc, hzz, hsafe, hv, hzf⟩)))
  refine hloop.mono (fun _ h => h) ?_ le_rfl
  change l + 1 + (1 + (1 + (fuel * (C * (T₀ + 1) + l + 5) + C * Φ (d₀, a₀) s₀ + 2))) ≤
    (C + l + 5) * (fuel * (T₀ + 1) + Φ (d₀, a₀) s₀ + 1)
  nlinarith [Nat.zero_le (fuel * T₀ * (l + 5)), Nat.zero_le (Φ (d₀, a₀) s₀ * (l + 5))]

end RealizesRand

/-- Run a randomized body a runtime-bounded number of times. -/
@[expose] def randIterate (body : δ × σ → ProbOracleComp Memory.Op.Result σ) (d : δ) :
    ℕ → σ → ProbOracleComp Memory.Op.Result σ
  | 0, a => pure a
  | n + 1, a => body (d, a) >>= randIterate body d n

/-- Loops whose bodies agree at a fixed environment agree. -/
theorem randIterate_congr {ε : Type} (body : δ × σ → ProbOracleComp Memory.Op.Result σ)
    (step : ε × σ → ProbOracleComp Memory.Op.Result σ) (d : δ) (e : ε)
    (h : ∀ a, body (d, a) = step (e, a)) (n : ℕ) (a : σ) :
    randIterate body d n a = randIterate step e n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change body (d, a) >>= randIterate body d n = step (e, a) >>= randIterate step e n
    rw [h]
    exact congrArg _ (funext ih)

/-- **Reached states.** An invariant indexed by the number of iterations, established at the
start and preserved by every supported body outcome, holds at every supported loop outcome. -/
theorem randIterate_inv {w : ℕ} {body : δ × σ → ProbOracleComp Memory.Op.Result σ} {d : δ}
    (I : ℕ → σ → Memory.State → Prop)
    (hstep : ∀ j a s, I j a s → ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (body (d, a)) s).support →
        I (j + 1) b s') :
    ∀ (n : ℕ) (j : ℕ) (a : σ) (s : Memory.State), I j a s → ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (randIterate body d n a) s).support →
        I (j + n) b s'
  | 0, j, a, s, h, b, s', hm => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)
    exact h
  | n + 1, j, a, s, h, b, s', hm => by
    change (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (body (d, a) >>= randIterate body d n) s).support at hm
    rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨⟨c, t⟩, hc, hm⟩ := hm
    have := randIterate_inv I hstep n (j + 1) c t (hstep j a s h c t hc) b s' hm
    rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- The largest value of `g` at the states that the loop `loop` (iterations of a body) reaches
after fewer than `fuel` iterations from `a` and `s`. -/
@[expose] def iterationMax (loop : ℕ → σ → ProbOracleComp Memory.Op.Result σ)
    (g : σ → Memory.State → ℕ) (fuel : ℕ) (a : σ) (s : Memory.State) : ℕ :=
  (Finset.range fuel).sup fun j => pathMax (loop j a) g s

/-- A grade bounded everywhere bounds its iteration maximum. -/
theorem iterationMax_le {loop : ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    {g : σ → Memory.State → ℕ} {K : ℕ} (h : ∀ b s, g b s ≤ K) (fuel : ℕ) (a : σ)
    (s : Memory.State) : iterationMax loop g fuel a s ≤ K :=
  Finset.sup_le fun _ _ => (pathCost_mono h s).trans_eq (pathMax_const _ _ _)

/-- A constant grade bounds its iteration maximum. -/
theorem iterationMax_const (loop : ℕ → σ → ProbOracleComp Memory.Op.Result σ) (K fuel : ℕ)
    (a : σ) (s : Memory.State) : iterationMax loop (fun _ _ => K) fuel a s ≤ K :=
  iterationMax_le (fun _ _ => le_rfl) fuel a s

/-- With a constant grade, `fuel` iterations are charged the constant each. -/
@[simp, client_simps] theorem mul_iterationMax_const
    (loop : ℕ → σ → ProbOracleComp Memory.Op.Result σ) (K fuel : ℕ) (a : σ) (s : Memory.State) :
    fuel * iterationMax loop (fun _ _ => K) fuel a s = fuel * K := by
  rcases Nat.eq_zero_or_pos fuel with rfl | h
  · simp
  · congr 1
    refine le_antisymm (iterationMax_const loop K fuel a s) ?_
    exact (pathMax_const (loop 0 a) K s).symm.trans_le
      (Finset.le_sup (f := fun j => pathMax (loop j a) (fun _ _ => K) s) (Finset.mem_range.mpr h))

/-- With a constant grade, `fuel` iterations are charged the constant and control each. -/
@[simp, client_simps] theorem mul_iterationMax_const_add_one
    (loop : ℕ → σ → ProbOracleComp Memory.Op.Result σ) (K fuel : ℕ) (a : σ) (s : Memory.State) :
    fuel * (iterationMax loop (fun _ _ => K) fuel a s + 1) = fuel * (K + 1) := by
  rw [Nat.mul_add, mul_iterationMax_const, Nat.mul_add]

/-- Every supported state reached before the cutoff is bounded by the iteration maximum. -/
theorem le_iterationMax {w : ℕ} {loop : ℕ → σ → ProbOracleComp Memory.Op.Result σ}
    {g : σ → Memory.State → ℕ} {fuel j : ℕ} {a b : σ} {s s' : Memory.State} (hj : j < fuel)
    (hm : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (loop j a) s).support) :
    g b s' ≤ iterationMax loop g fuel a s :=
  (le_pathMax hm).trans
    (Finset.le_sup (f := fun j => pathMax (loop j a) g s) (Finset.mem_range.mpr hj))

namespace RealizesRand

/-- **Loops with canonical budgets.** A body certified over the environment `δ` iterates the
client's step `step` at the environment `D d` (`hbody`; `D` and `step` may be the identity and
the body itself). The per-iteration time and `rand` budgets are the maxima of the body's over
the states reached before the cutoff, and the body's domain is required at each of them; both
are stated for the client's loop `randIterate step (D d)`. -/
theorem iterateMax {ε : Type} (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {step : ε × σ → ProbOracleComp Memory.Op.Result σ} {D : δ → ε}
    (hbody : ∀ d a, body (d, a) = step (D d, a))
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    (h : RealizesRand .exact body (appendWords input output) output safe time calls) :
    RealizesRand .exact (fun (⟨⟨d, a⟩, fuel⟩ : (δ × σ) × ℕ) => randIterate step (D d) fuel a)
      (((appendWords input output).prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
        (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ⟨⟨d, a⟩, fuel⟩ s => ∀ j < fuel, ∀ b s',
        (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
          (randIterate step (D d) j a) s).support → safe w (d, b) s')
      (fun ⟨⟨d, a⟩, fuel⟩ s => fuel * (iterationMax (randIterate step (D d)) (fun b => time (d, b))
        fuel a s + 1))
      (fun ⟨⟨d, a⟩, fuel⟩ s => fuel *
        iterationMax (randIterate step (D d)) (fun b => calls (d, b)) fuel a s) := by
  have hl : ∀ d n a, randIterate body d n a = randIterate step (D d) n a :=
    fun d => randIterate_congr body step d (D d) (hbody d)
  refine ((iterate input output (loop := randIterate body) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun x s => iterationMax (randIterate step (D x.1.1)) (fun b => time (x.1.1, b)) x.2 x.1.2 s)
    (fun x s => iterationMax (randIterate step (D x.1.1)) (fun b => calls (x.1.1, b)) x.2 x.1.2 s)
    h).congr fun x => hl x.1.1 x.2 x.1.2).consequence
    fun _ ⟨⟨d, a⟩, _⟩ s _ _ hs => ⟨fun j hj b s' hm => ?_, le_rfl, le_rfl⟩
  rw [hl] at hm
  exact ⟨hs j hj b s' hm, le_iterationMax (g := fun b => time (d, b)) hj hm,
    le_iterationMax (g := fun b => calls (d, b)) hj hm⟩

end RealizesRand

namespace RealizesRand

/-- **Amortized loops at the client's step.** `iteratePotential` for `randIterate step (D d)`,
with the body certified over the environment `δ` (`hbody`, as in `iterateMax`): the domain asks,
at every state reached before the cutoff, for the body's domain and for each of its outcomes the
potential inequalities; the loop costs `fuel * (T + 1) + Φ` and at most `fuel * R + Ψ` coins, with
the potentials at the start. -/
theorem iteratePotentialAt {ε : Type} (input : δ ↪ (Fin k → ℕ)) (output : σ ↪ (Fin l → ℕ))
    {body : δ × σ → ProbOracleComp Memory.Op.Result σ}
    {step : ε × σ → ProbOracleComp Memory.Op.Result σ} {D : δ → ε}
    (hbody : ∀ d a, body (d, a) = step (D d, a))
    {safe : ℕ → δ × σ → Memory.State → Prop} {time calls : δ × σ → Memory.State → ℕ}
    (Φ Ψ : δ × σ → Memory.State → ℕ) (T R : (δ × σ) × ℕ → Memory.State → ℕ)
    (h : RealizesRand .exact body (appendWords input output) output safe time calls) :
    RealizesRand .exact (fun (⟨⟨d, a⟩, fuel⟩ : (δ × σ) × ℕ) => randIterate step (D d) fuel a)
      (((appendWords input output).prodMap (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
        (Fin.appendEquiv (k + l) 1).toEmbedding) output
      (fun w ⟨⟨d, a⟩, fuel⟩ s => ∀ j < fuel, ∀ b s',
        (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
          (randIterate step (D d) j a) s).support → safe w (d, b) s' ∧
        ∀ b' s'', (b', s'') ∈ ((Memory.spec w).toRandomized.withCoins.run
            (step (D d, b)) s').support →
          time (d, b) s' + Φ (d, b') s'' ≤ T ((d, a), fuel) s + Φ (d, b) s' ∧
            calls (d, b) s' + Ψ (d, b') s'' ≤ R ((d, a), fuel) s + Ψ (d, b) s')
      (fun ⟨initial, fuel⟩ s => fuel * (T (initial, fuel) s + 1) + Φ initial s)
      (fun ⟨initial, fuel⟩ s => fuel * R (initial, fuel) s + Ψ initial s) := by
  have hl : ∀ d n a, randIterate body d n a = randIterate step (D d) n a :=
    fun d => randIterate_congr body step d (D d) (hbody d)
  refine ((iteratePotential input output (loop := randIterate body) (fun _ _ => rfl)
    (fun _ _ _ => rfl) Φ Ψ T R h).congr fun x => hl x.1.1 x.2 x.1.2).consequence
    fun _ ⟨⟨d, a⟩, _⟩ s _ _ hs => ⟨fun j hj b s' hm => ?_, le_rfl, le_rfl⟩
  rw [hl] at hm
  obtain ⟨hsafe, hpot⟩ := hs j hj b s' hm
  exact ⟨hsafe, fun b' s'' hm' => hpot b' s'' (hbody d b ▸ hm')⟩

end RealizesRand

section While

variable (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
  (body : δ × σ → ProbOracleComp Memory.Op.Result σ)

/-- A guarded randomized loop with a cutoff: it runs the body while the guard holds, at most
`n` times. -/
@[expose] def randWhile (d : δ) : ℕ → σ → ProbOracleComp Memory.Op.Result σ
  | 0, a => pure a
  | n + 1, a => if guard d a then body (d, a) >>= randWhile d n else pure a

/-- The body guarded by the loop's test, which returns the state unchanged once it fails. -/
@[expose] def guardedBody (x : δ × σ) : ProbOracleComp Memory.Op.Result σ :=
  if guard x.1 x.2 then body x else pure x.2

/-- Once the guard fails, the guarded iteration returns the state unchanged. -/
theorem randIterate_guardedBody_of_not (d : δ) (a : σ) (hg : ¬guard d a) (n : ℕ) :
    randIterate (guardedBody guard body) d n a = pure a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change guardedBody guard body (d, a) >>= _ = _
    rw [guardedBody, ite_eq_right hg, pure_bind, ih]

/-- A guarded loop is the iteration of its guarded body for the whole cutoff. -/
theorem randWhile_eq_randIterate (d : δ) (n : ℕ) (a : σ) :
    randWhile guard body d n a = randIterate (guardedBody guard body) d n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    by_cases hg : guard d a
    · change (if guard d a then body (d, a) >>= randWhile guard body d n else pure a) =
        guardedBody guard body (d, a) >>= _
      rw [ite_eq_left hg, guardedBody, ite_eq_left hg]
      exact congrArg _ (funext ih)
    · rw [randIterate_guardedBody_of_not guard body d a hg]
      change (if guard d a then _ else pure a) = _
      rw [ite_eq_right hg]

end While

end Cslib.WordRAM.Realization
