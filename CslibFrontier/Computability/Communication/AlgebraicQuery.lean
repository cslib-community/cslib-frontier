/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.QueryComplexity.AlgebraicOr

/-!
# Communication protocols from algebraic query algorithms

The **transfer principle** of [AaronsonWigderson2009], Theorem 4.11. Let `A` be a Boolean function
on `{0, 1} ^ (n + 1)`, and let a query algorithm ask for values of its multilinear extension to a
finite field `F`. Give Alice the half of `A` where the first bit is `false` and Bob the half where
it is `true`. The multilinear extension at a point is a sum of one term that Alice can compute and
one that Bob can compute, so the two players simulate the algorithm: for each request each of them
sends their term, and both then know the answer and the next request. A run with at most `T`
requests costs at most `2 T ⌈log₂ |F|⌉` bits.

The source states the cost as `O(T n log |F|)`: in its protocol one player at a time sends the
requested point with their term. The player who receives that message learns the answer; the sender
does not, although a later request may depend on it. Here both terms are sent for every request, and
the point is not sent, since both players know it.

A randomized query algorithm is a distribution on programs, and the same simulation gives a
public-coin protocol with the same distribution of outputs. The simulation uses no division, so
for the multilinear extension itself it is stated over every finite commutative ring.

## Main results

* `Cslib.Communication.exists_protocol_run_eq_interpret`: a program whose answers can be assembled
  from an `m`-bit message of each player is simulated with `2 m` bits per request.
* `Cslib.Communication.exists_protocol_run_eq_interpret_multilinearExtension`: queries to the
  multilinear extension.
* `Cslib.Communication.exists_protocol_of_computesFromExtensions_one`: Theorem 4.11.
* `Cslib.Communication.exists_publicCoin_map_run_eq_interpret_multilinearExtension`: Theorem 4.11
  for randomized algorithms.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Theorem 4.11.
-/

public section

open MvPolynomial

namespace Cslib.Communication

open BitString

/-- **A query program is simulated by a protocol.** Suppose that for each request `q` Alice and Bob
can each compute a message of `m` bits from their input, and `combine q` assembles an answer from
the two messages. Then for every program and every `T` there is a protocol of depth at most
`T (2 m)` that, on every pair of inputs and every function answering the requests, returns what the
program returns, provided the run makes at most `T` requests and `combine` gives the right answer to
each of them. -/
theorem exists_protocol_run_eq_interpret {ι β : Type} {X W : Type*} {spec : OracleSpec.{0, 0} ι}
    [Nonempty β] {m : ℕ} (aliceMsg : X → ι → BitString m) (bobMsg : W → ι → BitString m)
    (combine : (q : ι) → BitString m → BitString m → spec q) (program : OracleComp spec β)
    (T : ℕ) :
    ∃ P : Protocol X W β, P.depth ≤ T * (2 * m) ∧
      ∀ x w (answer : (q : ι) → spec q), (OracleComp.queriesWith answer program).length ≤ T →
        (∀ q ∈ OracleComp.queriesWith answer program,
          combine q (aliceMsg x q) (bobMsg w q) = answer q) →
          P.run x w = OracleComp.interpret (m := Id) answer program := by
  induction program using PFunctor.FreeM.induction generalizing T with
  | pure b => exact ⟨.output b, Nat.zero_le _, fun _ _ _ _ _ => rfl⟩
  | lift_bind q cont ih =>
    cases T with
    | zero =>
      exact ⟨.output (Classical.arbitrary β), Nat.zero_le _,
        fun _ _ _ h _ => absurd h (Nat.not_succ_le_zero _)⟩
    | succ T =>
      choose P hdepth hrun using fun r : spec q => ih r T
      refine ⟨Protocol.aliceSend m (fun x => aliceMsg x q) fun u =>
        Protocol.bobSend m (fun w => bobMsg w q) fun v => P (combine q u v), ?_,
        fun x w answer hlen hcombine => ?_⟩
      · refine (Protocol.depth_aliceSend_le fun u =>
          Protocol.depth_bobSend_le fun v => hdepth _).trans_eq ?_
        ring
      · rw [Protocol.run_aliceSend, Protocol.run_bobSend, hcombine q (List.mem_cons_self ..)]
        exact hrun (answer q) x w answer (Nat.le_of_succ_le_succ hlen)
          fun q' hq' => hcombine q' (List.mem_cons_of_mem _ hq')

variable {F : Type} [Fintype F] {n : ℕ}

/-- **Queries to the multilinear extension** [AaronsonWigderson2009], Theorem 4.11: let Alice hold
the half `x` and Bob the half `w` of a Boolean function on `{0, 1} ^ (n + 1)`, according to its
first bit. For every program querying its multilinear extension over the finite commutative ring
`F` and every `T`, there is a protocol of depth at most `T (2 ⌈log₂ |F|⌉)` returning what the
program returns whenever the run makes at most `T` requests. -/
theorem exists_protocol_run_eq_interpret_multilinearExtension [CommRing F] {β : Type}
    (program : OracleComp (fun _ : Fin (n + 1) → F => F) β) (T : ℕ) :
    ∃ P : Protocol ((Fin n → Bool) → Bool) ((Fin n → Bool) → Bool) β,
      P.depth ≤ T * (2 * Nat.clog 2 (Fintype.card F)) ∧
        ∀ x w, let answer : (Fin (n + 1) → F) → F := fun y =>
            eval y (multilinearExtension fun z =>
              bitVal F (bif z 0 then w (Fin.tail z) else x (Fin.tail z)))
          (OracleComp.queriesWith answer program).length ≤ T →
            P.run x w = OracleComp.interpret (m := Id) answer program := by
  classical
  have : Nonempty β := ⟨OracleComp.interpret (m := Id) (fun _ => (0 : F)) program⟩
  obtain ⟨code⟩ : Nonempty (F ↪ BitString (Nat.clog 2 (Fintype.card F))) :=
    Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.le_pow_clog one_lt_two _
  have hcode : Function.LeftInverse (Function.invFun code) code :=
    Function.leftInverse_invFun code.injective
  obtain ⟨P, hdepth, hrun⟩ := exists_protocol_run_eq_interpret
    (spec := fun _ : Fin (n + 1) → F => F)
    (fun (x : (Fin n → Bool) → Bool) y =>
      code ((1 - y 0) * eval (Fin.tail y) (multilinearExtension fun z => bitVal F (x z))))
    (fun (w : (Fin n → Bool) → Bool) y =>
      code (y 0 * eval (Fin.tail y) (multilinearExtension fun z => bitVal F (w z))))
    (fun _ u v => Function.invFun code u + Function.invFun code v) program T
  refine ⟨P, hdepth, fun x w hlen => hrun x w _ hlen fun y _ => ?_⟩
  rw [hcode, hcode]
  rw [eval_multilinearExtension_fin_succ]
  simp only [Fin.cons_zero, Fin.tail_cons, Bool.cond_false, Bool.cond_true]

/-- **Aaronson–Wigderson, Theorem 4.11** [AaronsonWigderson2009]: if a program computes the
predicate `g` of Boolean functions on `{0, 1} ^ (n + 1)` from their multilinear extensions over the
finite field `F`, with at most `T` requests, then Alice, holding the half of the function where the
first bit is `false`, and Bob, holding the other half, compute `g` with at most `2 T ⌈log₂ |F|⌉`
bits. A polynomial of degree at most one in each variable extending a Boolean function is its
multilinear extension. -/
theorem exists_protocol_of_computesFromExtensions_one [Field F] {T : ℕ}
    {g : ((Fin (n + 1) → Bool) → Bool) → Bool}
    {program : OracleComp (fun _ : Fin (n + 1) → F => F) Bool}
    (h : ComputesFromExtensions 1 g program)
    (hT : ∀ (f : (Fin (n + 1) → Bool) → Bool) (p : MvPolynomial (Fin (n + 1)) F),
      p ∈ restrictDegree (Fin (n + 1)) F 1 → (∀ z, eval (bitPoint z) p = bitVal F (f z)) →
        (OracleComp.queriesWith ((fun y => eval y p) : (Fin (n + 1) → F) → F) program).length ≤ T) :
    ∃ P : Protocol ((Fin n → Bool) → Bool) ((Fin n → Bool) → Bool) Bool,
      P.depth ≤ T * (2 * Nat.clog 2 (Fintype.card F)) ∧
        ∀ x w, P.run x w = g fun z => bif z 0 then w (Fin.tail z) else x (Fin.tail z) := by
  obtain ⟨P, hdepth, hrun⟩ := exists_protocol_run_eq_interpret_multilinearExtension program T
  refine ⟨P, hdepth, fun x w => ?_⟩
  have hdeg := multilinearExtension_mem_restrictDegree (R := F) fun z : Fin (n + 1) → Bool =>
    bitVal F (bif z 0 then w (Fin.tail z) else x (Fin.tail z))
  have hcube := eval_multilinearExtension (R := F) fun z : Fin (n + 1) → Bool =>
    bitVal F (bif z 0 then w (Fin.tail z) else x (Fin.tail z))
  exact (hrun x w (hT _ _ hdeg hcube)).trans (h _ _ hdeg hcube)

/-- **Theorem 4.11 for randomized algorithms** [AaronsonWigderson2009]: let `μ` be a distribution on
programs querying the multilinear extension over the finite commutative ring `F` such that no
program in its support makes more than `T` requests on any Boolean function. Then a public-coin
protocol with at most `2 T ⌈log₂ |F|⌉` bits has on every pair of halves the same distribution of
outputs. -/
theorem exists_publicCoin_map_run_eq_interpret_multilinearExtension [CommRing F] {β : Type}
    (μ : PMF (OracleComp (fun _ : Fin (n + 1) → F => F) β)) (T : ℕ)
    (hT : ∀ program ∈ μ.support, ∀ f : (Fin (n + 1) → Bool) → Bool,
      (OracleComp.queriesWith ((fun y => eval y (multilinearExtension fun z => bitVal F (f z))) :
        (Fin (n + 1) → F) → F) program).length ≤ T) :
    ∃ ν : PublicCoin ((Fin n → Bool) → Bool) ((Fin n → Bool) → Bool) β,
      ν.depth ≤ (T * (2 * Nat.clog 2 (Fintype.card F)) : ℕ) ∧
        ∀ x w, ν.map (fun P => P.run x w) = μ.map fun program =>
          OracleComp.interpret (m := Id)
            ((fun y => eval y (multilinearExtension fun z =>
              bitVal F (bif z 0 then w (Fin.tail z) else x (Fin.tail z)))) :
                (Fin (n + 1) → F) → F) program := by
  choose P hdepth hrun using fun program : OracleComp (fun _ : Fin (n + 1) → F => F) β =>
    exists_protocol_run_eq_interpret_multilinearExtension (n := n) program T
  refine ⟨μ.map P, PublicCoin.depth_le_iff.mpr fun Q hQ => ?_, fun x w => ?_⟩
  · obtain ⟨program, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hQ
    exact_mod_cast hdepth program
  · rw [PMF.map_comp]
    ext b
    simp only [PMF.map_apply]
    refine tsum_congr fun program => ?_
    by_cases hp : μ program = 0
    · simp [hp]
    · rw [Function.comp_apply,
        hrun program x w (hT program ((μ.mem_support_iff _).mpr hp) fun z =>
          bif z 0 then w (Fin.tail z) else x (Fin.tail z))]

end Cslib.Communication
