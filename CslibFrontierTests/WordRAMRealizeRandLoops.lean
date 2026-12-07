/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Tactic.RealizeRand

/-! Randomized loops charged along a potential (`RealizesRand.iteratePotentialAt`), reached-state
invariants, admissibility rules, support rewrites, and `realize` on a wide structure
environment. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMRealizeRandLoops

open Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-! ## An amortized loop -/

/-- An iteration that spends its whole state `a` and leaves `0`. -/
def drain (x : ℕ × ℕ) : ProbOracleComp Memory.Op.Result ℕ :=
  (fun _ => 0) <$> coinWord x.2

/-- The outcomes of `drain` are `0`, with memory unchanged. -/
theorem drain_support {w : ℕ} {x : ℕ × ℕ} {s s' : Memory.State} {b : ℕ}
    (h : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run (drain x) s).support) :
    b = 0 ∧ s' = s := by
  rw [drain, RandomizedSpec.run_map, PMF.mem_support_map_iff] at h
  obtain ⟨⟨c, t⟩, hc, he⟩ := h
  obtain ⟨-, rfl⟩ := mem_support_run_coinWord.mp hc
  exact ⟨(Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩

/-- With a body whose time is its state, charging every iteration the maximum would cost
`fuel * a`; along the potential `Φ (d, a) = a` the loop costs `fuel + a`. -/
theorem realizesRand_drainLoop (hb : RealizesRand .exact drain WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun x _ => x.2) (fun _ _ => 1)) :
    RealizesRand .exact (fun x : (ℕ × ℕ) × ℕ => randIterate drain x.1.1 x.2 x.1.2)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun x _ => x.2 + x.1.2) (fun x _ => x.2) := by
  refine (RealizesRand.iteratePotentialAt (D := id) WordEncoding.encode WordEncoding.encode
    (fun _ _ => rfl) (fun x _ => x.2) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) hb).consequence
    fun w x s _ _ _ => ⟨fun j _ b s' _ => ⟨trivial, fun b' s'' hm => ?_⟩, by simp, by simp⟩
  obtain ⟨rfl, -⟩ := drain_support hm
  simp

/-- The amortized loop certificate is a certified call for `realize`. -/
example (hb : RealizesRand .exact drain WordEncoding.encode
      WordEncoding.encode (fun _ _ _ => True) (fun x _ => x.2) (fun _ _ => 1)) :
    RealizesRand .exact (fun d : ℕ × ℕ => do
        let r ← randIterate drain d.1 d.2 d.1
        pure r)
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun d _ => d.2 + d.1) (fun d _ => d.2) := by
  realize [realizesRand_drainLoop hb]

/-! ## Reached states, admissibility and outcomes -/

/-- Every state that `drain`'s loop reaches is its initial state or `0`. -/
example {w n a : ℕ} {s : Memory.State} :
    ∀ j < n, ∀ b s', (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (randIterate drain 7 j a) s).support → b = a ∨ b = 0 :=
  forall_reached_of_inv (fun _ b _ => b = a ∨ b = 0) (fun b _ => b = a ∨ b = 0) (Or.inl rfl)
    (fun _ _ _ _ _ _ hm => Or.inr (drain_support hm).1) fun _ _ _ _ h => h

/-- A read then a coin over the value read is admissible when the address is allocated. -/
example {w a : ℕ} {s : Memory.State} (ha : a < s.frontier) :
    RandValid w (OracleComp.liftRight (Memory.read a) >>= fun v => coinWord v) s :=
  randValid_read_bind ha (by
    simpa using randValid_coinWord_bind (k := fun i => pure i) fun _ _ => randValid_pure _ _)

/-- The outcomes after a read are those of the continuation at the cell. -/
example {w a : ℕ} {s s' : Memory.State} {b : ℕ}
    (h : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (OracleComp.liftRight (Memory.read a) >>= fun v => pure (v + 1)) s).support) :
    b = s.mem a + 1 ∧ s' = s := by
  rw [mem_support_run_read_bind] at h
  simpa using h

/-! ## A wide structure environment -/

/-- Seventeen words. -/
structure Wide where
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  a7 : ℕ
  a8 : ℕ
  a9 : ℕ
  a10 : ℕ
  a11 : ℕ
  a12 : ℕ
  a13 : ℕ
  a14 : ℕ
  a15 : ℕ
  a16 : ℕ

/-- One word per field. -/
private word_enc_structure encWide : Wide where
  a0 : wordWords, a1 : wordWords, a2 : wordWords, a3 : wordWords, a4 : wordWords,
  a5 : wordWords, a6 : wordWords, a7 : wordWords, a8 : wordWords, a9 : wordWords,
  a10 : wordWords, a11 : wordWords, a12 : wordWords, a13 : wordWords, a14 : wordWords,
  a15 : wordWords, a16 : wordWords

instance : WordEncoding Wide := ⟨17, encWide⟩

/-- A coin over a word, added to another. -/
def callee (x : (ℕ × ℕ × ℕ) × ℕ) : ProbOracleComp Memory.Op.Result ℕ := do
  let c ← coinWord x.2
  pure (x.1.1 + c)

/-- Two calls on words of a 17-word structure environment and live words. -/
def wideStep : (Wide × ℕ × ℕ) × (ℕ × ℕ) → ProbOracleComp Memory.Op.Result ℕ
  | ((e, j, p), (r, _)) => do
    let c' ← callee ((e.a3, j, e.a16), e.a12 + p)
    callee ((e.a7, r, e.a9), c')

/-- `realize` locates the words of a wide environment by its pair structure (R4). -/
example (h : RealizesRand .exact callee WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand .exact wideStep WordEncoding.encode WordEncoding.encode
      (fun w x _ => Fits w (x.1.1.a12 + x.1.2.2)) (fun _ _ => 0) (fun _ _ => 2) := by
  realize [h]

/-- A method taking a whole 17-word structure, three words and two constants. -/
def wideTail (x : Wide × ℕ × ℕ × ℕ × ℕ × ℕ) : ProbOracleComp Memory.Op.Result ℕ := do
  let c ← coinWord x.2.1
  pure (x.1.a5 + c + x.2.2.2.2.1)

/-- R8: a call passing the whole structure `d.1` and the environment's words, with constants,
is wired by the structure's field tuple. -/
example (h : RealizesRand .exact wideTail WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand .exact (fun d : Wide × ℕ × ℕ × ℕ => wideTail (d.1, d.2.1, d.2.2.1, d.2.2.2, 0, 0))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0)
      (fun _ _ => 1) := by
  realize [h]

/-- R8, deterministic: the same call shape. -/
example (tail : Wide × ℕ × ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ)
    (h : Realizes .exact tail WordEncoding.encode WordEncoding.encode (fun _ _ _ => True)
      (fun _ _ => 0)) :
    Realizes .exact (fun d : Wide × ℕ × ℕ × ℕ => tail (d.1, d.2.1, d.2.2.1, d.2.2.2, 0, 0))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by
  realize [h]

/-- An argument record chosen by the parity of a counter, as a definition. -/
def pickArg (a b d : ℕ) : (ℕ × ℕ × ℕ) × ℕ := if d % 2 = 0 then ((a, b, d), b) else ((b, a, d), a)

/-- R12: a randomized call whose argument is computed by a definition with an `if`. -/
example (h : RealizesRand .exact callee WordEncoding.encode WordEncoding.encode
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => 1)) :
    RealizesRand .exact (fun d : ℕ × ℕ × ℕ => callee (pickArg d.1 d.2.1 d.2.2))
      WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 2) (fun _ _ => 0)
      (fun _ _ => 1) := by
  realize [h]

end CslibFrontierTests.WordRAMRealizeRandLoops
