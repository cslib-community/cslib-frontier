/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.Computability.WordRAM.Realization.RandomCost
public import CslibFrontier.Computability.WordRAM.Realization.Absorb

/-!
# Derived rules for randomized realizations

`RealizesRand` (`CslibFrontier.Computability.WordRAM.Realization.Random`) states one uniform
time and `rand` budget for every path. Its sequencing rule asks for continuation budgets `T`, `R`
that hold at every supported intermediate outcome. This module supplies the canonical choices,
so that composed certificates need no invented bounds:

* `RealizesRand.bindMax`: the continuation's budgets are maximized over the first client's
  outcomes by `pathMax`, which unfolds by `simp` on every client form
  (`CslibFrontier.Computability.WordRAM.Realization.RandomCost`); only the continuation's domain
  remains quantified over the support.
* `RealizesRand.bind_of_run`: a first client with one outcome, such as a lifted deterministic
  client (`run_liftRight_eq`), passes its answer and memory in closed form.
* `RealizesRand.bind_coinWord`: after a coin `coinWord n` the continuation is required at every
  `i ≤ n`, and its budgets are maximized over `Finset.range (n + 1)`.

Uniform worst-case budgets compose additively, so the time of a composed certificate is in
general larger than the path maximum `randCost` of the composed client: the exact law kernel
`ExecRandLaw` carries one time bound for all paths, so the costs of two sequential parts are
maximized separately. The two agree when the first part has one path. A judgment with time
exactly `randCost + work`, as `Realizes` has `memoryCost + work`, would need a kernel that
couples each native path with its client path; the grades here are instead stated with the
canonical maxima `pathMax`, which `simp` evaluates on every client form.

## Main results

* `RealizesRand.reindex`: call a certified randomized method on selected live words.
* `RealizesRand.mono_mul`: absorb a constant multiple into the exchange factor.
* `RealizesRand.consequence_valid`: weaken the domain using the client's admissibility.
* `RealizesRand.bindMax`, `RealizesRand.bind_of_run`, `RealizesRand.bind_coinWord`,
  `RealizesRand.bind_liftRight`: sequencing with canonical budgets.
* `RealizesRand.coinWord`: a coin over a live word, as `coinWord`.
* `run_liftRight_eq`, `run_pure_eq`, `mem_support_run_coinWord`,
  `mem_support_run_coinWord_bind`, `mem_support_run_pure`: closed forms of runs and supports.

The rules are original derived infrastructure over `RealizesRand`.
-/

@[expose] public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {B : Basis} {ε δ α β : Type} {k l m : ℕ}

/-- A lifted deterministic client has one outcome at every width: the interpreter's. -/
theorem run_liftRight_eq (w : ℕ) (p : Memory.Prog α) (s : Memory.State) :
    (Memory.spec w).toRandomized.withCoins.run (OracleComp.liftRight p) s =
      PMF.pure ((Memory.spec 0).clientResult s p, (Memory.spec 0).clientState s p) := by
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized]
  unfold Cslib.DataStructure.eval
  rw [clientResult_width, clientState_width]

/-- A returned value has one outcome and leaves memory unchanged. -/
theorem run_pure_eq (w : ℕ) (a : α) (s : Memory.State) :
    (Memory.spec w).toRandomized.withCoins.run
      (pure a : ProbOracleComp Memory.Op.Result α) s = PMF.pure (a, s) := rfl

/-- A coin's outcomes are the words `i ≤ n`, with memory unchanged. -/
theorem mem_support_run_coinWord {w n a : ℕ} {s s' : Memory.State} :
    (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (coinWord n) s).support ↔
      a ≤ n ∧ s' = s := by
  rw [coinWord, RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample,
    ProbComp.eval_unifFin, PMF.map_comp, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨c, -, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨Nat.lt_succ_iff.mp c.isLt, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨⟨a, Nat.lt_succ_of_le ha⟩, by simp, rfl⟩

/-- The outcomes after a coin are the continuation's outcomes at some word `i ≤ n`. -/
theorem mem_support_run_coinWord_bind {w n : ℕ} {k : ℕ → ProbOracleComp Memory.Op.Result α}
    {s s' : Memory.State} {b : α} :
    (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (coinWord n >>= k) s).support ↔
      ∃ i ≤ n, (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (k i) s).support := by
  rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨⟨i, t⟩, hi, hm⟩
    obtain ⟨hle, rfl⟩ := mem_support_run_coinWord.mp hi
    exact ⟨i, hle, hm⟩
  · rintro ⟨i, hi, hm⟩
    exact ⟨(i, s), mem_support_run_coinWord.mpr ⟨hi, rfl⟩, hm⟩

/-- The outcome of a returned value. -/
@[simp] theorem mem_support_run_pure {w : ℕ} {a b : α} {s s' : Memory.State} :
    (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (pure a : ProbOracleComp Memory.Op.Result α) s).support ↔ b = a ∧ s' = s := by
  rw [run_pure_eq, PMF.mem_support_pure_iff, Prod.mk.injEq]

namespace Realizes

variable {p : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
  {safe : ℕ → δ → Memory.State → Prop}

/-- A deterministic certificate without local work, as a randomized one whose time is the
memory charge. -/
theorem toRand₀ (h : Realizes B p input output safe (fun _ _ => 0)) :
    RealizesRand B (fun d => OracleComp.liftRight (p d)) input output safe
      (fun d s => memoryCost (p d) s) (fun _ _ => 0) :=
  h.toRand

/-- A certified returned value, as a randomized client with no time and no coin. -/
theorem toRandPure {f : δ → α}
    (h : Realizes B (fun d => (pure (f d) : Memory.Prog α)) input output safe (fun _ _ => 0)) :
    RealizesRand B (fun d => (pure (f d) : ProbOracleComp Memory.Op.Result α)) input output safe
      (fun _ _ => 0) (fun _ _ => 0) :=
  h.toRand

end Realizes

namespace RealizesRand

variable {p : δ → ProbOracleComp Memory.Op.Result α} {input : δ ↪ (Fin k → ℕ)}
  {output : α ↪ (Fin l → ℕ)} {safe : ℕ → δ → Memory.State → Prop}
  {time calls time' : δ → Memory.State → ℕ}

/-- **Method calls.** A fixed input-index map rewires registers: a certified randomized method
runs on words selected from a larger environment, with no native computation. -/
theorem reindex (h : RealizesRand B p input output safe time calls)
    (f : ε → δ) (env : ε ↪ (Fin m → ℕ)) (ix : Fin k → Fin m)
    (hw : ∀ e i, input (f e) i = env e (ix i)) :
    RealizesRand B (fun e => p (f e)) env output
      (fun w e s => safe w (f e) s) (fun e s => time (f e) s) (fun e s => calls (f e) s) := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, fun frontier src tmp => emit frontier (src ∘ ix) tmp, ?_⟩
  intro r frontier src tmp hi hd hf hs
  obtain ⟨hnw, hrun⟩ := he frontier (src ∘ ix) tmp hi (fun i j => hd (ix i) j) hf
    (fun i => hs (ix i))
  refine ⟨hnw, fun w e x hx hin hsafe hv => ?_⟩
  have hin' : x.regs ∘ (src ∘ ix) = input (f e) := by
    funext i
    exact (congrFun hin (ix i)).trans (hw e i).symm
  exact hrun w (f e) x hx hin' hsafe hv

/-- A time within a constant multiple of another grade plus one is absorbed by the exchange
factor; the emitter, scratch and `rand` budget are unchanged. -/
theorem mono_mul (h : RealizesRand B p input output safe time calls) (K : ℕ)
    (htime : ∀ d s, time d s ≤ K * (time' d s + 1)) :
    RealizesRand B p input output safe time' calls := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C * (K + 1), emit, fun frontier src tmp hi hd hf hs => ?_⟩
  obtain ⟨hnw, hrun⟩ := he frontier src tmp hi hd hf hs
  refine ⟨hnw, fun w d x hx hin hsafe hv => (hrun w d x hx hin hsafe hv).mono (fun _ h => h)
    ?_ le_rfl⟩
  have h1 := htime d (memoryState frontier x)
  have h2 : time d (memoryState frontier x) + 1 ≤
      (K + 1) * (time' d (memoryState frontier x) + 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left C h2

/-- Strengthen the visible domain and enlarge the budgets, using besides the entry fits and
memory well-formedness the admissibility of the client from the entry memory. -/
theorem consequence_valid {safe' : ℕ → δ → Memory.State → Prop}
    {calls' : δ → Memory.State → ℕ}
    (h : RealizesRand B p input output safe time calls)
    (hsafe : ∀ w d s, (∀ i, Fits w (input d i)) → Memory.WellFormed w s →
      (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s (p d) → safe' w d s →
      safe w d s ∧ time d s ≤ time' d s ∧ calls d s ≤ calls' d s) :
    RealizesRand B p input output safe' time' calls' := by
  obtain ⟨n, C, emit, he⟩ := h
  refine ⟨n, C, emit, fun frontier src tmp hi hd hf hs => ?_⟩
  obtain ⟨hnw, hrun⟩ := he frontier src tmp hi hd hf hs
  refine ⟨hnw, fun w d x hx hin hsafe' hv => ?_⟩
  obtain ⟨hsafe, htime, hcalls⟩ := hsafe w d _
    (fun i => congrFun hin i ▸ hx.1 (src i)) (wellFormed_memoryState hx) hv hsafe'
  exact (hrun w d x hx hin hsafe hv).mono (fun _ h => h)
    (Nat.mul_le_mul_left C (Nat.add_le_add_right htime 1)) hcalls

/-- **A coin over a live word**, in the `coinWord` form. -/
theorem coinWord (input : δ ↪ (Fin k → ℕ)) (i : Fin k) :
    RealizesRand B (fun d => Realization.coinWord (input d i)) input
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True)
      (fun _ _ => 1) (fun _ _ => 1) :=
  coin input i

/-- A coin over a live word, with its constant time absorbed. -/
theorem coinWord₀ (input : δ ↪ (Fin k → ℕ)) (i : Fin k) :
    RealizesRand B (fun d => Realization.coinWord (input d i)) input
      (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding (fun _ _ _ => True)
      (fun _ _ => 0) (fun _ _ => 1) :=
  (coinWord input i).mono_mul 1 fun _ _ => le_rfl

/-- Absorb one unit of fixed control into the exchange factor. -/
theorem drop_one (h : RealizesRand B p input output safe (fun d s => time d s + 1) calls) :
    RealizesRand B p input output safe time calls :=
  h.mono_mul 2 fun _ _ => by omega

section Bind

variable {q : δ × α → ProbOracleComp Memory.Op.Result β} {answer : α ↪ (Fin l → ℕ)}
  {output : β ↪ (Fin m → ℕ)}
  {safeP : ℕ → δ → Memory.State → Prop} {safeQ : ℕ → δ × α → Memory.State → Prop}
  {timeP callsP : δ → Memory.State → ℕ} {timeQ callsQ : δ × α → Memory.State → ℕ}

/-- **Sequencing with canonical budgets.** The continuation's time and `rand` budgets are
maximized over the first client's outcomes; its domain is required at each of them. -/
theorem bindMax (hP : RealizesRand B p input answer safeP timeP callsP)
    (hQ : RealizesRand B q (appendWords input answer) output safeQ timeQ callsQ) :
    RealizesRand B (fun d => p d >>= fun a => q (d, a)) input output
      (fun w d s => safeP w d s ∧ ∀ a s',
        (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (p d) s).support →
          safeQ w (d, a) s')
      (fun d s => timeP d s + pathMax (p d) (fun a => timeQ (d, a)) s + 1)
      (fun d s => callsP d s + pathMax (p d) (fun a => callsQ (d, a)) s) :=
  (bind hP hQ (fun d => pathMax (p d) (fun a => timeQ (d, a)))
    (fun d => pathMax (p d) (fun a => callsQ (d, a)))).consequence
    fun _ _ _ _ _ h => ⟨⟨h.1, fun _ _ hm => ⟨h.2 _ _ hm, le_pathMax (g := fun a => timeQ (_, a)) hm,
      le_pathMax (g := fun a => callsQ (_, a)) hm⟩⟩,
      le_rfl, le_rfl⟩

/-- **Sequencing after a client with one outcome**, such as a lifted deterministic client
(`run_liftRight_eq`) or a returned value: the continuation runs at its answer and memory, given
in closed form. -/
theorem bind_of_run (hP : RealizesRand B p input answer safeP timeP callsP)
    (hQ : RealizesRand B q (appendWords input answer) output safeQ timeQ callsQ)
    (reply : δ → Memory.State → α) (next : δ → Memory.State → Memory.State)
    (hrun : ∀ w d s, (Memory.spec w).toRandomized.withCoins.run (p d) s =
      PMF.pure (reply d s, next d s)) :
    RealizesRand B (fun d => p d >>= fun a => q (d, a)) input output
      (fun w d s => safeP w d s ∧ safeQ w (d, reply d s) (next d s))
      (fun d s => timeP d s + timeQ (d, reply d s) (next d s) + 1)
      (fun d s => callsP d s + callsQ (d, reply d s) (next d s)) :=
  (bind hP hQ (fun d s => timeQ (d, reply d s) (next d s))
    (fun d s => callsQ (d, reply d s) (next d s))).consequence
    fun w d s _ _ h => ⟨⟨h.1, fun a s' hm => by
      rw [hrun, PMF.mem_support_pure_iff] at hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      exact ⟨h.2, le_rfl, le_rfl⟩⟩, le_rfl, le_rfl⟩

/-- **Sequencing after a coin** `coinWord (n d)`: the continuation is required at every word
`i ≤ n d`, with memory unchanged, and its budgets are maximized over them. -/
theorem bind_coinWord {n : δ → ℕ} {answer : ℕ ↪ (Fin l → ℕ)}
    {q : δ × ℕ → ProbOracleComp Memory.Op.Result β} {safeQ : ℕ → δ × ℕ → Memory.State → Prop}
    {timeQ callsQ : δ × ℕ → Memory.State → ℕ}
    (hP : RealizesRand B (fun d => Realization.coinWord (n d)) input answer safeP timeP callsP)
    (hQ : RealizesRand B q (appendWords input answer) output safeQ timeQ callsQ) :
    RealizesRand B (fun d => Realization.coinWord (n d) >>= fun a => q (d, a)) input output
      (fun w d s => safeP w d s ∧ ∀ i ≤ n d, safeQ w (d, i) s)
      (fun d s => timeP d s + (Finset.range (n d + 1)).sup (fun i => timeQ (d, i) s) + 1)
      (fun d s => callsP d s + (Finset.range (n d + 1)).sup (fun i => callsQ (d, i) s)) :=
  (bindMax hP hQ).consequence fun w d s _ _ h => ⟨⟨h.1, fun a s' hm => by
      obtain ⟨ha, rfl⟩ := mem_support_run_coinWord.mp hm
      exact h.2 a ha⟩, by rw [pathMax_coinWord], by rw [pathMax_coinWord]⟩

/-- **Sequencing after a deterministic certificate.** The continuation runs at the
interpreter's answer and memory, and the deterministic part makes no `rand` call. -/
theorem bind_liftRight {p₀ : δ → Memory.Prog α} {workP : δ → Memory.State → ℕ}
    (hP : Realizes B p₀ input answer safeP workP)
    (hQ : RealizesRand B q (appendWords input answer) output safeQ timeQ callsQ) :
    RealizesRand B (fun d => OracleComp.liftRight (p₀ d) >>= fun a => q (d, a)) input output
      (fun w d s => safeP w d s ∧ safeQ w (d, (Memory.spec 0).clientResult s (p₀ d))
        ((Memory.spec 0).clientState s (p₀ d)))
      (fun d s => memoryCost (p₀ d) s + workP d s + timeQ (d, (Memory.spec 0).clientResult s (p₀ d))
        ((Memory.spec 0).clientState s (p₀ d)) + 1)
      (fun d s => callsQ (d, (Memory.spec 0).clientResult s (p₀ d))
        ((Memory.spec 0).clientState s (p₀ d))) :=
  (bind_of_run (p := fun d => OracleComp.liftRight (p₀ d)) hP.toRand hQ
    (fun d s => (Memory.spec 0).clientResult s (p₀ d))
    (fun d s => (Memory.spec 0).clientState s (p₀ d))
    fun w d s => run_liftRight_eq w (p₀ d) s).consequence
    fun _ _ _ _ _ h => ⟨h, le_rfl, (Nat.zero_add _).le⟩

end Bind

end RealizesRand

end Cslib.WordRAM.Realization
