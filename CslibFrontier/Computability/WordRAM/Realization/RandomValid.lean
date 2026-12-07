/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
public import CslibFrontier.Computability.WordRAM.Realization.RandomRules

/-!
# Admissibility and reached states of clients with coins

A flat program from a randomized certificate (`RealizesRand.exists_init_program`,
`RealizesRand.exists_standard_init_program`) needs the client's admissibility at the initial
memory: every memory call on every path is valid (`RandValid w p s`, the demonic validity of the
client over `(Memory.spec w).toRandomized.withCoins`). The rules here derive it compositionally,
one per client form, with the continuation required at the outcomes of the first client, which
are closed forms after a returned value, a memory call or a coin. The support lemmas state these
outcomes as `simp` rewrites, and `forall_reached_of_inv` turns a loop invariant into the
reached-state domains that `realize` states for loops.

## Main definitions

* `RandValid w p s`: admissibility of the client `p` from memory `s` at word size `w`.

## Main results

* `randValid_pure`, `randValid_bind`, `randValid_coinWord_bind`, `randValid_liftRight`,
  `randValid_liftRight_bind`, `randValid_read_bind`, `randValid_write_bind`, `randValid_ite`,
  `randValid_map`, `randValid_randIterate`: admissibility, form by form.
* `mem_support_run_liftRight_bind`, `mem_support_run_read_bind`, `mem_support_run_write_bind`:
  the outcomes after a lifted deterministic client, a read and a write.
* `forall_reached_of_inv`: an iteration-indexed invariant gives every reached-state domain of a
  `randIterate` loop.

The rules are original infrastructure over the randomized specification semantics.
-/

@[expose] public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

variable {α β γ δ σ : Type} {w : ℕ}

/-- Admissibility of a client with coins at word size `w` from memory `s`. -/
abbrev RandValid (w : ℕ) (p : ProbOracleComp Memory.Op.Result α) (s : Memory.State) : Prop :=
  (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s p

/-! ## Outcomes -/

/-- After a lifted deterministic client, the continuation runs at the interpreter's answer and
memory. -/
theorem mem_support_run_liftRight_bind {p : Memory.Prog γ}
    {k : γ → ProbOracleComp Memory.Op.Result α} {s s' : Memory.State} {b : α} :
    (b, s') ∈
        ((Memory.spec w).toRandomized.withCoins.run (OracleComp.liftRight p >>= k) s).support ↔
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (k ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p)).support := by
  rw [RandomizedSpec.run_bind, run_liftRight_eq, PMF.pure_bind]

/-- After a read, the continuation runs at the cell's value. -/
@[simp] theorem mem_support_run_read_bind {a : ℕ} {k : ℕ → ProbOracleComp Memory.Op.Result α}
    {s s' : Memory.State} {b : α} :
    (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (OracleComp.liftRight (Memory.read a) >>= k) s).support ↔
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (k (s.mem a)) s).support :=
  mem_support_run_liftRight_bind

/-- After a write, the continuation runs at the updated memory. -/
@[simp] theorem mem_support_run_write_bind {a v : ℕ}
    {k : Unit → ProbOracleComp Memory.Op.Result α} {s s' : Memory.State} {b : α} :
    (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (OracleComp.liftRight (Memory.write a v) >>= k) s).support ↔
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (k ())
        ⟨Function.update s.mem a v, s.frontier⟩).support :=
  mem_support_run_liftRight_bind

/-! ## Admissibility -/

theorem randValid_pure (a : α) (s : Memory.State) :
    RandValid w (pure a : ProbOracleComp Memory.Op.Result α) s :=
  .pure _ _

/-- A sequence is admissible when its first client is, and its continuation is at every
outcome. -/
theorem randValid_bind {p : ProbOracleComp Memory.Op.Result α}
    {k : α → ProbOracleComp Memory.Op.Result β} {s : Memory.State} (hp : RandValid w p s)
    (hk : ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run p s).support →
      RandValid w (k a) s') :
    RandValid w (p >>= k) s :=
  StateTransitionSpec.DemonicValid.bind hp fun a s' _ hrun =>
    hk a s' (RandomizedSpec.mem_support_run_of_clientRun
      (D := (Memory.spec w).toRandomized.withCoins) hrun)

/-- A coin is always admissible; the continuation is needed at every word `i ≤ n`. -/
theorem randValid_coinWord_bind {n : ℕ} {k : ℕ → ProbOracleComp Memory.Op.Result α}
    {s : Memory.State} (hk : ∀ i ≤ n, RandValid w (k i) s) : RandValid w (coinWord n >>= k) s := by
  rw [coinWord, bind_map_left]
  exact RandomizedSpec.demonicValid_sample_bind fun i => hk i.val (Nat.lt_succ_iff.mp i.isLt)

/-- A lifted deterministic client is admissible when its history is valid. -/
theorem randValid_liftRight {p : Memory.Prog α} {s : Memory.State}
    (h : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p)) :
    RandValid w (OracleComp.liftRight p) s :=
  RandomizedSpec.demonicValid_liftRight
    (StateTransitionSpec.toRandomized_demonicValid_of_validHistory h)

/-- A lifted deterministic client followed by a continuation at its answer and memory. -/
theorem randValid_liftRight_bind {p : Memory.Prog γ} {k : γ → ProbOracleComp Memory.Op.Result α}
    {s : Memory.State} (hp : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p))
    (hk : RandValid w (k ((Memory.spec 0).clientResult s p)) ((Memory.spec 0).clientState s p)) :
    RandValid w (OracleComp.liftRight p >>= k) s :=
  randValid_bind (randValid_liftRight hp) fun a s' h => by
    rw [run_liftRight_eq, PMF.mem_support_pure_iff] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hk

theorem randValid_read_bind {a : ℕ} {k : ℕ → ProbOracleComp Memory.Op.Result α}
    {s : Memory.State} (ha : a < s.frontier) (hk : RandValid w (k (s.mem a)) s) :
    RandValid w (OracleComp.liftRight (Memory.read a) >>= k) s :=
  randValid_liftRight_bind ⟨ha, trivial⟩ hk

theorem randValid_write_bind {a v : ℕ} {k : Unit → ProbOracleComp Memory.Op.Result α}
    {s : Memory.State} (ha : a < s.frontier) (hv : Fits w v)
    (hk : RandValid w (k ()) ⟨Function.update s.mem a v, s.frontier⟩) :
    RandValid w (OracleComp.liftRight (Memory.write a v) >>= k) s :=
  randValid_liftRight_bind ⟨⟨ha, hv⟩, trivial⟩ hk

theorem randValid_ite {c : Prop} [Decidable c] {p q : ProbOracleComp Memory.Op.Result α}
    {s : Memory.State} (hp : c → RandValid w p s) (hq : ¬c → RandValid w q s) :
    RandValid w (if c then p else q) s := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

theorem randValid_map {f : α → β} {p : ProbOracleComp Memory.Op.Result α} {s : Memory.State}
    (h : RandValid w p s) : RandValid w (f <$> p) s := by
  rw [← bind_pure_comp]
  exact randValid_bind h fun _ _ _ => randValid_pure _ _

/-- A loop is admissible when an iteration-indexed invariant gives each iteration's
admissibility and is kept by the iteration's outcomes. -/
theorem randValid_randIterate {body : δ × σ → ProbOracleComp Memory.Op.Result σ} {d : δ}
    (I : ℕ → σ → Memory.State → Prop) (N : ℕ)
    (h : ∀ j < N, ∀ a s, I j a s → RandValid w (body (d, a)) s ∧
      ∀ b s', (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (body (d, a)) s).support →
        I (j + 1) b s') :
    ∀ n j a s, j + n ≤ N → I j a s → RandValid w (randIterate body d n a) s
  | 0, _, a, s, _, _ => randValid_pure a s
  | n + 1, j, a, s, hn, hI => randValid_bind (h j (by omega) a s hI).1 fun b s' hb =>
      randValid_randIterate I N h n (j + 1) b s' (by omega) ((h j (by omega) a s hI).2 b s' hb)

/-! ## Reached states of loops -/

/-- **Reached-state domains from an invariant.** An invariant indexed by the number of iterations,
true at the start and kept by every outcome of the body, gives the body's domain `P` at every
state reached before the cutoff when it implies it: the domain that `realize` states for
`randIterate step D n a` (`RealizesRand.iterateMax`). -/
theorem forall_reached_of_inv {body : δ × σ → ProbOracleComp Memory.Op.Result σ} {d : δ}
    {n : ℕ} {a : σ} {s : Memory.State} (I : ℕ → σ → Memory.State → Prop)
    (P : σ → Memory.State → Prop) (h₀ : I 0 a s)
    (hstep : ∀ j a s, I j a s → ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (body (d, a)) s).support →
        I (j + 1) b s')
    (hP : ∀ j < n, ∀ b s', I j b s' → P b s') :
    ∀ j < n, ∀ b s', (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (randIterate body d j a) s).support → P b s' := fun j hj b s' hm =>
  hP j hj b s' (by simpa using randIterate_inv I hstep j 0 a s h₀ b s' hm)

end Cslib.WordRAM.Realization
