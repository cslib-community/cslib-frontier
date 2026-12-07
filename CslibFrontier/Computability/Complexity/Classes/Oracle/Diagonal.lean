/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Foundations.Data.BitString.ShortWords
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Diagonalizing oracles against query-bounded deterministic programs

An oracle language is often assembled from one independent block of data per length, such that
whether a word belongs to it depends only on the blocks up to the length of the word. Consider
countably many families `D i` of deterministic word-query programs and a property `accepts n` of
the block at length `n`. Suppose that for all large `n` an adversary can, without changing any
answer that `D i n` receives, replace an empty block at `n` by one on which `accepts n` disagrees
with the output of `D i n`. Then some assembly of blocks defeats every family: for each `i` there is
an `n` at which `D i n`, run against the oracle, does not answer whether `accepts n` holds of the
block at `n` (`Cslib.Complexity.exists_oracle_diagonal_of_blocks`).

The instance with blocks that are sets of words, where the oracle keeps the words of length `n`
from block `n`, is the combinatorial core of the theorem of Baker, Gill and Solovay
[Arora and Barak, Theorem 3.7][AroraBarak09]: if `D i n` makes fewer than `2 ^ n` requests for all
large `n`, against every oracle, then some oracle language `B` defeats every family on the question
whether `B` has a word of length `n` (`Cslib.Complexity.exists_oracle_diagonal`). The adversary
adds an unrequested word of length `n` exactly when the family answers negatively.

The assembly is built in stages along an enumeration of the families. Every stage has decided the
blocks up to some length and left the others empty, and the next one extends it so that whatever is
decided later the next family stays defeated (`Cslib.Complexity.exists_forall_of_blocks`, which
speaks of any countably many requirements on the assembly). For query programs, the next stage
chooses a length `n` beyond it at which the adversary succeeds, installs the adversary's block at
`n`, and then decides every block up to a length covering `n` and the longest request. So the
lengths chosen by successive stages increase strictly, and by locality
(`Cslib.OracleComp.interpret_id_congr`) the final oracle receives the same requests and the same
answers as at that stage.

The construction uses choice and is not claimed to be computable. The counting step of the second
result uses `Cslib.BitString.exists_length_eq_notMem` from the binary-word API.

## Main results

* `Cslib.Complexity.exists_forall_of_blocks`: blocks chosen in stages meet countably many
  requirements, each of which one stage can secure.
* `Cslib.Complexity.exists_oracle_diagonal_of_blocks`: one assembly of blocks defeats every family
  that an adversary can defeat one length at a time.
* `Cslib.Complexity.exists_oracle_diagonal`: one oracle defeats every query-bounded family.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

variable {Operation : Type}

/-- One stage defeats `D`. It extends an assembly `b`, whose blocks above length `m` are empty,
by a block at one length above `m`, and decides every block up to a new length `m'`: any assembly
agreeing with the extension up to length `m'` is defeated at some `n`. -/
private theorem stage {Block : ℕ → Type*} {empty : ∀ n, Block n}
    {oracle : (∀ n, Block n) → Set (List Bool)}
    (hlocal : ∀ (b b' : ∀ n, Block n) (w : List Bool), (∀ n ≤ w.length, b n = b' n) →
      (w ∈ oracle b ↔ w ∈ oracle b'))
    {D : ℕ → WordQueryComp Operation Bool} {accepts : ∀ n, Block n → Prop}
    (hadversary : ∀ᶠ n in Filter.atTop, ∀ b : ∀ n, Block n, b n = empty n → ∃ x : Block n,
      (∀ q ∈ OracleComp.queriesWith (languageOracle (oracle b)) (D n),
        q.2 ∈ oracle (Function.update b n x) ↔ q.2 ∈ oracle b) ∧
      ¬(OracleComp.interpret (m := Id) (languageOracle (oracle b)) (D n) = true ↔ accepts n x))
    (b : ∀ n, Block n) (m : ℕ) (hb : ∀ n, m < n → b n = empty n) :
    ∃ (m' : ℕ) (b' : ∀ n, Block n), m < m' ∧ (∀ n, m' < n → b' n = empty n) ∧
      (∀ n ≤ m, b' n = b n) ∧
      ∃ n, ∀ c : ∀ n, Block n, (∀ k ≤ m', c k = b' k) →
        ¬(OracleComp.interpret (m := Id) (languageOracle (oracle c)) (D n) = true ↔
          accepts n (c n)) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hadversary
  set n := max N (m + 1) with hn
  obtain ⟨x, hagree, hdefeat⟩ := hN n (le_max_left _ _) b (hb n (by omega))
  set Q := OracleComp.queriesWith (languageOracle (oracle b)) (D n)
  set m' := n + (Q.map fun q => q.2.length).sum with hm'
  refine ⟨m', Function.update b n x, by omega, fun k hk => ?_,
    fun k hk => Function.update_of_ne (by omega) _ _, n, fun c hc => ?_⟩
  · rw [Function.update_of_ne (by omega), hb k (by omega)]
  -- `c` answers every request of the stage as `b` does, and has the adversary's block at `n`
  have hsame : ∀ q ∈ Q, q.2 ∈ oracle c ↔ q.2 ∈ oracle b := fun q hq => by
    have hlen : q.2.length ≤ m' :=
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun q => q.2.length) hq)).trans
        (Nat.le_add_left _ _)
    exact (hlocal c _ q.2 fun k hk => hc k (hk.trans hlen)).trans (hagree q hq)
  rw [(interpret_languageOracle_congr (D n) hsame).1, hc n (by omega), Function.update_self]
  exact hdefeat

/-- **Blocks chosen in stages.** Let `Met i` be countably many requirements on a family of blocks,
one block for each length. Suppose that for each `i`, any family whose blocks above a length `m` are
empty can be changed above `m` only, to one whose blocks above some length `m'` are empty, such that
every family agreeing with it up to `m'` meets `Met i`. Then some family meets all requirements. -/
theorem exists_forall_of_blocks {ι : Type*} [Countable ι] {Block : ℕ → Type*}
    (empty : ∀ n, Block n) (Met : ι → (∀ n, Block n) → Prop)
    (hstage : ∀ i (b : ∀ n, Block n) (m : ℕ), (∀ n, m < n → b n = empty n) →
      ∃ (m' : ℕ) (b' : ∀ n, Block n), (∀ n, m' < n → b' n = empty n) ∧
        (∀ n ≤ m, b' n = b n) ∧ ∀ c : ∀ n, Block n, (∀ k ≤ m', c k = b' k) → Met i c) :
    ∃ b : ∀ n, Block n, ∀ i, Met i b := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨empty, isEmptyElim⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  -- a stage is an assembly with a length above which its blocks are empty
  let Data := {p : (∀ n, Block n) × ℕ // ∀ n, p.2 < n → p.1 n = empty n}
  have hstep (k : ℕ) (p : Data) := hstage (e k) p.val.1 p.val.2 p.property
  let seq : ℕ → Data := Nat.rec ⟨(empty, 0), fun _ _ => rfl⟩ fun k p =>
    ⟨((hstep k p).choose_spec.choose, max (hstep k p).choose (p.val.2 + 1)),
      fun n hn => (hstep k p).choose_spec.choose_spec.1 n ((le_max_left _ _).trans_lt hn)⟩
  -- each stage keeps the blocks up to the previous length and moves that length up
  have hmono (k : ℕ) : (seq k).val.2 < (seq (k + 1)).val.2 ∧
      ∀ n ≤ (seq k).val.2, (seq (k + 1)).val.1 n = (seq k).val.1 n :=
    ⟨lt_max_of_lt_right (Nat.lt_succ_self _), (hstep k (seq k)).choose_spec.choose_spec.2.1⟩
  have hbound_mono : StrictMono fun k => (seq k).val.2 :=
    strictMono_nat_of_lt_succ fun k => (hmono k).1
  -- later stages agree with stage `k` up to its length
  have hstable (k j : ℕ) (hkj : k ≤ j) (n : ℕ) (hn : n ≤ (seq k).val.2) :
      (seq j).val.1 n = (seq k).val.1 n := by
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih => exact ((hmono j).2 n (hn.trans (hbound_mono.monotone hkj))).trans ih
  -- the limit takes block `n` from stage `n`
  have hlimit (k n : ℕ) (hn : n ≤ (seq k).val.2) : (seq n).val.1 n = (seq k).val.1 n := by
    have hnn : n ≤ (seq n).val.2 := hbound_mono.id_le n
    exact (le_total n k).elim (fun h => (hstable n k h n hnn).symm) fun h => hstable k n h n hn
  refine ⟨fun n => (seq n).val.1 n, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := he i
  obtain ⟨-, -, hmet⟩ := (hstep k (seq k)).choose_spec.choose_spec
  exact hmet _ fun l hl => hlimit (k + 1) l (hl.trans (le_max_left _ ((seq k).val.2 + 1)))

/-- **A diagonal oracle assembled from blocks.** Let an oracle language be assembled from one block
for each length, such that whether a word belongs to it depends only on the blocks up to the length
of the word. Let `D i` be countably many families of deterministic word-query programs, and suppose
that for each `i` and all large `n`, whenever the block at `n` is `empty n`, some block `x` can be
put at `n` without changing the membership of any word that `D i n` requests, such that `D i n` does
not answer whether `accepts n x` holds. Then some assembly `b` defeats each family: for every `i`
there is an `n` at which `D i n`, run against the oracle assembled from `b`, does not answer whether
`accepts n (b n)` holds. -/
theorem exists_oracle_diagonal_of_blocks {ι : Type} [Countable ι] {Block : ℕ → Type*}
    (empty : ∀ n, Block n) (oracle : (∀ n, Block n) → Set (List Bool))
    (hlocal : ∀ (b b' : ∀ n, Block n) (w : List Bool), (∀ n ≤ w.length, b n = b' n) →
      (w ∈ oracle b ↔ w ∈ oracle b'))
    (D : ι → ℕ → WordQueryComp Operation Bool) (accepts : ∀ n, Block n → Prop)
    (hadversary : ∀ i, ∀ᶠ n in Filter.atTop, ∀ b : ∀ n, Block n, b n = empty n → ∃ x : Block n,
      (∀ q ∈ OracleComp.queriesWith (languageOracle (oracle b)) (D i n),
        q.2 ∈ oracle (Function.update b n x) ↔ q.2 ∈ oracle b) ∧
      ¬(OracleComp.interpret (m := Id) (languageOracle (oracle b)) (D i n) = true ↔
        accepts n x)) :
    ∃ b : ∀ n, Block n, ∀ i, ∃ n,
      ¬(OracleComp.interpret (m := Id) (languageOracle (oracle b)) (D i n) = true ↔
        accepts n (b n)) := by
  refine exists_forall_of_blocks empty _ fun i b m hb => ?_
  obtain ⟨m', b', -, hempty, hkeep, n, hn⟩ := stage hlocal (hadversary i) b m hb
  exact ⟨m', b', hempty, hkeep, fun c hc => ⟨n, hn c hc⟩⟩

/-- **An oracle defeating every query-bounded family.** Given countably many families of
deterministic word-query programs, where `D i n` makes at most `bound i n` requests against every
oracle language and `bound i n < 2 ^ n` for all large `n`, some oracle language `B` defeats each
family: for every `i` there is an `n` at which `D i n`, run against `B`, does not answer whether
`B` has a word of length `n`. -/
theorem exists_oracle_diagonal {ι : Type} [Countable ι]
    (D : ι → ℕ → WordQueryComp Operation Bool) (bound : ι → ℕ → ℕ)
    (hbound : ∀ i, ∀ᶠ n in Filter.atTop, bound i n < 2 ^ n)
    (hqueries : ∀ i n (A : Set (List Bool)),
      (OracleComp.queriesWith (languageOracle A) (D i n)).length ≤ bound i n) :
    ∃ B : Set (List Bool), ∀ i, ∃ n,
      ¬(OracleComp.interpret (m := Id) (languageOracle B) (D i n) = true ↔
        ∃ w ∈ B, w.length = n) := by
  classical
  -- block `n` is a set of words, of which the oracle keeps those of length `n`
  let oracle (b : ℕ → Set (List Bool)) : Set (List Bool) := {w | w ∈ b w.length}
  have hlocal (b b' : ℕ → Set (List Bool)) (w : List Bool) (h : ∀ n ≤ w.length, b n = b' n) :
      w ∈ oracle b ↔ w ∈ oracle b' := by
    change w ∈ b w.length ↔ w ∈ b' w.length
    rw [h _ le_rfl]
  obtain ⟨b, hb⟩ := exists_oracle_diagonal_of_blocks (Block := fun _ => Set (List Bool))
    (fun _ => ∅) oracle hlocal D
    (fun n x => ∃ w ∈ x, w.length = n) fun i => (hbound i).mono fun n hn b (hbn : b n = ∅) => by
      by_cases hacc : OracleComp.interpret (m := Id) (languageOracle (oracle b)) (D i n) = true
      · -- a positive answer: the block stays empty
        refine ⟨∅, fun q _ => ?_, by simp [hacc]⟩
        rw [Function.update_eq_self_iff.mpr hbn.symm]
      -- a negative answer: an unrequested word of length `n` is added
      set Q := (OracleComp.queriesWith (languageOracle (oracle b)) (D i n)).map Prod.snd with hQ
      obtain ⟨w, hwn, hwQ⟩ := BitString.exists_length_eq_notMem Q n <| by
        rw [hQ, List.length_map]
        exact (hqueries i n _).trans_lt hn
      refine ⟨{w}, fun q hq => ?_, fun h => hacc (h.mpr ⟨w, rfl, hwn⟩)⟩
      have hqw : q.2 ≠ w := fun h => hwQ (h ▸ List.mem_map_of_mem hq)
      change q.2 ∈ Function.update b n {w} q.2.length ↔ q.2 ∈ b q.2.length
      rcases eq_or_ne q.2.length n with hl | hl
      · rw [hl, Function.update_self, hbn]
        simp [hqw]
      · rw [Function.update_of_ne hl]
  -- a word of length `n` lies in the oracle exactly when it lies in block `n`
  refine ⟨oracle b, fun i => (hb i).imp fun n hn h => hn (h.trans ?_)⟩
  exact ⟨fun ⟨w, hw, hl⟩ => ⟨w, hl ▸ hw, hl⟩,
    fun ⟨w, hw, hl⟩ => ⟨w, show w ∈ b w.length from hl.symm ▸ hw, hl⟩⟩

end Cslib.Complexity
