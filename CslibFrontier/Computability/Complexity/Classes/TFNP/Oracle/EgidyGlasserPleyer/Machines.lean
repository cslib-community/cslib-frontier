/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
public import CslibFrontier.Computability.Complexity.Classes.Oracle.PartialOracle
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.TimeBound
import Mathlib.Algebra.MonoidAlgebra.Cardinal

/-!
# The machine enumerations of Egidy, Glaßer and Pleyer

The oracle construction of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026, Definition 2]
diagonalizes against an enumeration `F_1, F_2, …` of polynomial-time oracle transducers and
satisfies requirements of an enumeration `N_1, N_2, …` of nondeterministic polynomial-time oracle
machines, where machine `i` runs for at most `p_i(n) = n ^ i + i` steps (`timeBound`). This module
builds both enumerations from clocked oracle machines (`Cslib.Complexity.ClockedOracleMachine`).

## The model

The source's machines are relativized Turing machines; the construction uses them only through
their queries, their outputs and their accepting paths, and their time bound only to bound the
queries. Here:

* Index `i` decodes, from the first component of `Nat.unpair i`, an optional clocked machine (for
  `N_i`, with a certificate length). The second component is padding, so every machine occurs at
  arbitrarily large indices. A decoded entry is *admitted* at index `i` when its clock is bounded by
  `p_i` as below for every input length; otherwise, or when nothing is decoded, the entry is
  replaced by a fallback that makes no query of its own.
* The transducer `F_i` (`transducer`) runs the admitted machine, cuts or pads its output to the
  length of the input, requests that word, and returns it. This is the source's wrapper realizing
  its two assumptions on the `F_i`: they are length-respecting, and `F_i^O(x)` is among the
  queries of `F_i^O(x)` (its Eq. (2)). Admission asks `clock(n) + 1 ≤ p_i(n)`: one step per
  request of the machine and one for the final request. The fallback outputs `0^{|x|}`.
* The nondeterministic machine `N_i` is a verifier with a certificate length `c(n) ≥ 1`. Its
  computation paths on `v` are the certificates `y` of length `c(|v|)` (`certLength`), and path `y`
  is the run of the admitted machine on `⟨v, y⟩ = encProd encBits encBits (v, y)`
  (`verifierPath`), accepting when the machine outputs `[true]`. Admission asks
  `K(n) * (K(n) + 1) ≤ p_i(n)` for the clock `K(n)` on inputs `⟨v, y⟩` with `|v| = n`: a path
  requests at most `K(n)` words of at most `K(n)` symbols, so the requests of a path, written out
  and answered at one step per symbol and one per answer, fit into `p_i(|v|)` steps. Claim 46 of
  the source needs exactly this bound. The fallback has certificate length `1` and no accepting
  path.

Indices start at `0`; the source's indices start at `1`, and nothing about index `0` is used
beyond what holds for every index. The time bound of `F_i` on the length of its last request needs
`i ≥ 1`, as `p_0 = 1`.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.transducer`: `F_i`.
* `Cslib.Complexity.EgidyGlasserPleyer.certLength`, `.verifierPath`: the paths of `N_i`.
* `Cslib.Complexity.EgidyGlasserPleyer.acceptingPaths`, `.firstBits`: `α^A(i, v)` and `β^A(i, v)`
  [EgidyGlasserPleyer2026, Definition 3], relative to the language `A`. For a partial oracle `w`
  they are taken relative to `w.toSet`, which answers an undefined word *no*.

## Main results

* `Cslib.Complexity.EgidyGlasserPleyer.mul_add_one_pow_le_timeBound`: a clock `c * (n + 1) ^ d`
  is bounded by `p_i` once `c * 2 ^ d + d ≤ i`; hence every polynomially bounded function is
  bounded by `p_i` for all large `i` (`exists_forall_le_timeBound`).
* For `F_i`: `length_interpret_transducer` (length-respecting), `mem_queriesWith_transducer`
  (Eq. (2)), `length_queriesWith_transducer_le` and `length_le_of_mem_queriesWith_transducer` (at
  most `p_i(|x|)` requests of at most `p_i(|x|)` symbols), against every answer function.
* For `N_i`: `one_le_certLength`, `length_le_of_mem_queriesWith_verifierPath` and
  `sum_length_add_one_le` (the distinct requests `q` of a path satisfy
  `∑ (|q| + 1) ≤ p_i(|v|)`).
* `Cslib.Complexity.EgidyGlasserPleyer.acceptingPaths_eq_of_extends`: the accepting paths of a
  definite computation do not change when the oracle is extended (used in Claim 82).
* Completeness: `exists_interpret_transducer_eq` (every function computable in polynomial time
  relative to `A` is `F_i^A` on the inputs where it is length-respecting) and
  `exists_acceptingPaths_eq` (every verifier computable in polynomial time relative to `A`, with
  certificate length `c ≥ 1`, is some `N_i`), each at arbitrarily large indices.

The paper's Observations 4 and 5 are `Cslib.Complexity.PartialOracle.interpret_congr_of_eqOn`
applied to `transducer i x` and to `verifierPath i v y`.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open OracleComp Encoding

/-! ### Clocks bounded by `p_i` -/

/-- A clock `c * (n + 1) ^ d` is bounded by `p_i` at every input length once
`c * 2 ^ d + d ≤ i`. -/
theorem mul_add_one_pow_le_timeBound {c d i : ℕ} (h : c * 2 ^ d + d ≤ i) (n : ℕ) :
    c * (n + 1) ^ d ≤ timeBound i n := by
  unfold timeBound
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : c * (n + 1) ^ d ≤ c * 2 ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, i = d + k := ⟨i - d, by omega⟩
    have hk : c * 2 ^ d < 2 ^ k := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
    calc c * (n + 1) ^ d ≤ c * (2 * n) ^ d := by gcongr; omega
      _ = c * 2 ^ d * n ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ n ^ k * n ^ d := Nat.mul_le_mul_right _ (hk.le.trans (Nat.pow_le_pow_left hn k))
      _ = n ^ (d + k) := by rw [pow_add, mul_comm]
      _ ≤ n ^ (d + k) + (d + k) := Nat.le_add_right _ _

/-- A polynomially bounded function is bounded by `p_i` at every input length, for all large
`i`. -/
theorem exists_forall_le_timeBound {g : ℕ → ℕ} (hg : PolynomiallyBounded g) :
    ∃ i₀, ∀ i ≥ i₀, ∀ n, g n ≤ timeBound i n := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.mp hg
  exact ⟨c * 2 ^ d + d, fun i hi n => (h n).trans (mul_add_one_pow_le_timeBound hi n)⟩

/-! ### Decoding indices -/

/-- The entry decoded from index `i`: a fixed surjection from `ℕ` onto `Option T`, applied to the
first component of `Nat.unpair i`. The second component is padding. -/
private noncomputable def decodeEntry {T : Type} [Countable T] (i : ℕ) : Option T :=
  Classical.choose (exists_surjective_nat (Option T)) i.unpair.1

/-- Every entry is decoded at arbitrarily large indices. -/
private theorem exists_decodeEntry_eq {T : Type} [Countable T] (t : T) (m : ℕ) :
    ∃ i ≥ m, decodeEntry i = some t := by
  obtain ⟨k, hk⟩ := Classical.choose_spec (exists_surjective_nat (Option T)) (some t)
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by rw [decodeEntry, Nat.unpair_pair, hk]⟩

/-! ### The transducers `F_i` -/

open Classical in
/-- The clocked machine inside `F_i`: the decoded machine, when its clock plus one is bounded by
`p_i` at every input length. -/
private noncomputable def transducerMachine (i : ℕ) : Option ClockedOracleMachine :=
  (decodeEntry i).bind fun M => if ∀ n, M.clock n + 1 ≤ timeBound i n then some M else none

private theorem clock_add_one_le_of_transducerMachine_eq {i : ℕ} {M : ClockedOracleMachine}
    (h : transducerMachine i = some M) (n : ℕ) : M.clock n + 1 ≤ timeBound i n := by
  rw [transducerMachine, Option.bind_eq_some_iff] at h
  obtain ⟨M', -, h⟩ := h
  split_ifs at h with hM
  cases h
  exact hM n

/-- The run inside `F_i` on `x`: the admitted machine's run, or the empty word. -/
private noncomputable def transducerRaw (i : ℕ) (x : List Bool) :
    WordQueryComp Unit (List Bool) :=
  (transducerMachine i).elim (pure []) (·.run x)

/-- The transducer `F_i` of [EgidyGlasserPleyer2026, Definition 2], with the source's wrapper: it
runs the admitted machine on `x`, cuts or pads (with `false`) the output to length `|x|`, requests
that word, and returns it. -/
noncomputable def transducer (i : ℕ) (x : List Bool) : WordQueryComp Unit (List Bool) := do
  let z := (← transducerRaw i x).takeD x.length false
  let _ ← query ((), z)
  pure z

private theorem interpret_transducer (answer : Unit × List Bool → List Bool) (i : ℕ)
    (x : List Bool) :
    interpret (m := Id) answer (transducer i x) =
      (interpret (m := Id) answer (transducerRaw i x)).takeD x.length false := by
  simp only [transducer, bind_pure_comp, interpret_bind, interpret_map, interpret_query]
  rfl

private theorem queriesWith_transducer (answer : Unit × List Bool → List Bool) (i : ℕ)
    (x : List Bool) :
    queriesWith answer (transducer i x) = queriesWith answer (transducerRaw i x) ++
      [((), (interpret (m := Id) answer (transducerRaw i x)).takeD x.length false)] := by
  simp [transducer, queriesWith_bind]

/-- `F_i` is length-respecting: `|F_i^A(x)| = |x|`, against every answer function. -/
theorem length_interpret_transducer (answer : Unit × List Bool → List Bool) (i : ℕ)
    (x : List Bool) : (interpret (m := Id) answer (transducer i x)).length = x.length := by
  rw [interpret_transducer, List.takeD_length]

/-- **Eq. (2)** [EgidyGlasserPleyer2026]: the output of `F_i` is among its requests. -/
theorem mem_queriesWith_transducer (answer : Unit × List Bool → List Bool) (i : ℕ)
    (x : List Bool) :
    ((), interpret (m := Id) answer (transducer i x)) ∈ queriesWith answer (transducer i x) := by
  rw [queriesWith_transducer, interpret_transducer]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- `F_i` makes at most `p_i(|x|)` requests on `x`, against every answer function. -/
theorem length_queriesWith_transducer_le (answer : Unit × List Bool → List Bool) (i : ℕ)
    (x : List Bool) : (queriesWith answer (transducer i x)).length ≤ timeBound i x.length := by
  rw [queriesWith_transducer, List.length_append, List.length_singleton, transducerRaw]
  rcases h : transducerMachine i with _ | M
  · have : 1 ≤ timeBound i x.length := by
      unfold timeBound
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp
      · omega
    simpa using this
  · exact (Nat.add_le_add_right (M.length_queriesWith_run_le x answer) 1).trans
      (clock_add_one_le_of_transducerMachine_eq h x.length)

/-- Every word `F_i` requests on `x` has at most `p_i(|x|)` symbols, against every answer
function, for `i ≥ 1`. -/
theorem length_le_of_mem_queriesWith_transducer {i : ℕ} (hi : 0 < i)
    (answer : Unit × List Bool → List Bool) (x : List Bool) (q : Unit × List Bool)
    (hq : q ∈ queriesWith answer (transducer i x)) : q.2.length ≤ timeBound i x.length := by
  rw [queriesWith_transducer, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · rw [transducerRaw] at hq
    rcases h : transducerMachine i with _ | M
    · simp [h] at hq
    · rw [h] at hq
      exact (M.length_le_of_mem_queriesWith_run x answer q hq).trans
        (Nat.le_of_succ_le (clock_add_one_le_of_transducerMachine_eq h x.length))
  · rw [List.takeD_length, timeBound]
    exact (Nat.le_self_pow hi.ne' _).trans (Nat.le_add_right _ _)

/-- **Completeness of the `F_i`.** Every function computable in polynomial time relative to `A` is
`F_i^A` at arbitrarily large indices `i`, on every input where it is length-respecting. -/
theorem exists_interpret_transducer_eq {A : Set (List Bool)} {f : List Bool → List Bool}
    (hf : ComputableInPolyTimeWithOracle A f encBits encBits) (m : ℕ) :
    ∃ i ≥ m, ∀ x, (f x).length = x.length →
      interpret (m := Id) (languageOracle A) (transducer i x) = f x := by
  obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_interpret_run_eq hf
  obtain ⟨i₀, hi₀⟩ := exists_forall_le_timeBound (g := fun n => M.clock n + 1) (by fun_prop)
  obtain ⟨i, hi, hdec⟩ := exists_decodeEntry_eq M (m + i₀)
  have hmachine : transducerMachine i = some M := by
    rw [transducerMachine, hdec, Option.bind_some, ite_eq_left (hi₀ i (by omega))]
  refine ⟨i, by omega, fun x hx => ?_⟩
  rw [interpret_transducer, transducerRaw, hmachine]
  exact (congrArg (List.takeD x.length · false) (hM x)).trans
    (List.takeD_eq_take _ hx.ge |>.trans (List.take_of_length_le hx.le))

/-! ### The nondeterministic machines `N_i` -/

open Classical in
/-- The verifier inside `N_i` and its certificate length: the decoded pair `(M, c)`, when
`c(n) ≥ 1` and the clock `K(n)` of `M` on the inputs `⟨v, y⟩` with `|v| = n` and `|y| = c(n)`
satisfies `K(n) * (K(n) + 1) ≤ p_i(n)`, at every input length `n`. -/
private noncomputable def verifierMachine (i : ℕ) :
    Option (ClockedOracleMachine × Polynomial ℕ) :=
  (decodeEntry i).bind fun e =>
    if ∀ n, 1 ≤ e.2.eval n ∧ e.1.clock (2 * n + 1 + e.2.eval n) *
        (e.1.clock (2 * n + 1 + e.2.eval n) + 1) ≤ timeBound i n then some e else none

private theorem of_verifierMachine_eq {i : ℕ} {M : ClockedOracleMachine} {c : Polynomial ℕ}
    (h : verifierMachine i = some (M, c)) (n : ℕ) :
    1 ≤ c.eval n ∧ M.clock (2 * n + 1 + c.eval n) * (M.clock (2 * n + 1 + c.eval n) + 1) ≤
      timeBound i n := by
  rw [verifierMachine, Option.bind_eq_some_iff] at h
  obtain ⟨e, -, h⟩ := h
  split_ifs at h with he
  cases h
  exact he n

/-- The length of the computation paths of `N_i` on inputs of length `n`: the certificate length
of the admitted verifier, or `1`. -/
noncomputable def certLength (i n : ℕ) : ℕ :=
  (verifierMachine i).elim 1 fun e => e.2.eval n

/-- Paths have at least one bit, so their first bit is defined. -/
theorem one_le_certLength (i n : ℕ) : 1 ≤ certLength i n := by
  rw [certLength]
  rcases h : verifierMachine i with _ | ⟨M, c⟩
  · exact le_rfl
  · exact (of_verifierMachine_eq h n).1

/-- The computation path `y` of `N_i` on `v`: the admitted verifier's acceptance run on
`⟨v, y⟩`, or rejection without a request. -/
noncomputable def verifierPath (i : ℕ) (v y : List Bool) : WordQueryComp Unit Bool :=
  (verifierMachine i).elim (pure false) fun e => e.1.accept (encProd encBits encBits (v, y))

/-- `α^A(i, v)` [EgidyGlasserPleyer2026, Definition 3]: the accepting paths of `N_i^A(v)`. -/
@[expose] def acceptingPaths (A : Set (List Bool)) (i : ℕ) (v : List Bool) : Set (List Bool) :=
  {y | y.length = certLength i v.length ∧
    interpret (m := Id) (languageOracle A) (verifierPath i v y) = true}

/-- `β^A(i, v)` [EgidyGlasserPleyer2026, Definition 3]: the first bits of the accepting paths of
`N_i^A(v)`. -/
@[expose] def firstBits (A : Set (List Bool)) (i : ℕ) (v : List Bool) : Set Bool :=
  {b | ∃ y ∈ acceptingPaths A i v, y.head? = some b}

/-- A path of `N_i` on `v` with its admitted verifier `(M, c)` runs on an input of length
`2 |v| + 1 + c(|v|)`, and its requests are those of that run. -/
private theorem verifierPath_some {i : ℕ} {M : ClockedOracleMachine} {c : Polynomial ℕ}
    (h : verifierMachine i = some (M, c)) {v y : List Bool}
    (hy : y.length = certLength i v.length) :
    verifierPath i v y = M.accept (encProd encBits encBits (v, y)) ∧
      (encProd encBits encBits (v, y)).length = 2 * v.length + 1 + c.eval v.length := by
  rw [certLength, h] at hy
  refine ⟨by rw [verifierPath, h]; rfl, ?_⟩
  rw [length_encProd]
  simpa using hy

/-- Every word requested on a path of `N_i(v)` has at most `p_i(|v|)` symbols, against every
answer function. -/
theorem length_le_of_mem_queriesWith_verifierPath (answer : Unit × List Bool → List Bool)
    {i : ℕ} {v y : List Bool} (hy : y.length = certLength i v.length) (q : Unit × List Bool)
    (hq : q ∈ queriesWith answer (verifierPath i v y)) : q.2.length ≤ timeBound i v.length := by
  rcases h : verifierMachine i with _ | ⟨M, c⟩
  · simp [verifierPath, h] at hq
  · obtain ⟨hpath, hlen⟩ := verifierPath_some h hy
    rw [hpath, ClockedOracleMachine.queriesWith_accept] at hq
    have hK := M.length_le_of_mem_queriesWith_run _ answer q hq
    rw [hlen] at hK
    exact hK.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (of_verifierMachine_eq h v.length).2)

/-- **The requests of a path fit into its time bound** [EgidyGlasserPleyer2026, Claim 46]: the
distinct words `q` requested on a path of `N_i(v)`, each charged `|q| + 1` steps to write and
answer, take at most `p_i(|v|)` steps, against every answer function. -/
theorem sum_length_add_one_le (answer : Unit × List Bool → List Bool) {i : ℕ}
    {v y : List Bool} (hy : y.length = certLength i v.length) :
    ∑ q ∈ (queriesWith answer (verifierPath i v y)).toFinset, (q.2.length + 1) ≤
      timeBound i v.length := by
  rcases h : verifierMachine i with _ | ⟨M, c⟩
  · simp [verifierPath, h]
  · obtain ⟨hpath, hlen⟩ := verifierPath_some h hy
    set K := M.clock (2 * v.length + 1 + c.eval v.length)
    have hcount : (queriesWith answer (verifierPath i v y)).toFinset.card ≤ K := by
      refine (List.toFinset_card_le _).trans ?_
      rw [hpath, ClockedOracleMachine.queriesWith_accept]
      have := M.length_queriesWith_run_le (encProd encBits encBits (v, y)) answer
      rwa [hlen] at this
    calc ∑ q ∈ (queriesWith answer (verifierPath i v y)).toFinset, (q.2.length + 1)
        ≤ (queriesWith answer (verifierPath i v y)).toFinset.card * (K + 1) := by
          refine Finset.sum_le_card_nsmul _ _ _ fun q hq => ?_
          have hq := List.mem_toFinset.mp hq
          rw [hpath, ClockedOracleMachine.queriesWith_accept] at hq
          have := M.length_le_of_mem_queriesWith_run _ answer q hq
          rw [hlen] at this
          omega
      _ ≤ K * (K + 1) := Nat.mul_le_mul_right _ hcount
      _ ≤ timeBound i v.length := (of_verifierMachine_eq h v.length).2

/-- **The accepting paths of a definite computation are final** [EgidyGlasserPleyer2026, the
paragraph after Definition 2 and Observation 5]: when every path of `N_i^w(v)` is definite, every
extension `w'` of `w` has the same accepting paths. -/
theorem acceptingPaths_eq_of_extends {w w' : PartialOracle} {i : ℕ} {v : List Bool}
    (hdef : ∀ y, y.length = certLength i v.length → w.IsDefinite (verifierPath i v y))
    (hext : w.Extends w') : acceptingPaths w'.toSet i v = acceptingPaths w.toSet i v := by
  ext y
  simp only [acceptingPaths, Set.mem_ofPred_eq]
  refine and_congr_right fun hy => ?_
  rw [((hdef y hy).interpret_eq_of_extends hext).1]

/-- **Completeness of the `N_i`.** For every verifier `V` computable in polynomial time relative to
`A` and every certificate length `c ≥ 1`, at arbitrarily large indices `i` the accepting paths of
`N_i^A(x)` are the certificates of length `c(|x|)` that `V` accepts on `x`. -/
theorem exists_acceptingPaths_eq {A : Set (List Bool)} {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle A V (encProd encBits encBits) encBool)
    {c : Polynomial ℕ} (hc : ∀ n, 1 ≤ c.eval n) (m : ℕ) :
    ∃ i ≥ m, ∀ x, acceptingPaths A i x = {y | verifierSearch encBits c V x y} := by
  obtain ⟨M, hM⟩ := ClockedOracleMachine.exists_interpret_accept_eq hV
  obtain ⟨i₀, hi₀⟩ := exists_forall_le_timeBound
    (g := fun n => M.clock (2 * n + 1 + c.eval n) * (M.clock (2 * n + 1 + c.eval n) + 1))
    (by fun_prop)
  obtain ⟨i, hi, hdec⟩ := exists_decodeEntry_eq (M, c) (m + i₀)
  have hmachine : verifierMachine i = some (M, c) := by
    rw [verifierMachine, hdec, Option.bind_some,
      ite_eq_left fun n => ⟨hc n, hi₀ i (by omega) n⟩]
  refine ⟨i, by omega, fun x => ?_⟩
  ext y
  simp only [acceptingPaths, verifierSearch, certLength, verifierPath, hmachine, Option.elim,
    Set.mem_ofPred_eq, hM, encBits_apply, id_eq]

end Cslib.Complexity.EgidyGlasserPleyer
