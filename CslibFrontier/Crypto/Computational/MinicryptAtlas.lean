/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AverageCase
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Kolmogorov.AverageCase
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Commitment
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.IntegrityAndCCA
public import CslibFrontier.Crypto.Computational.MAC.Scheme
public import CslibFrontier.Crypto.Computational.OneWay.Weak
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.PseudorandomPermutation
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import Mathlib.Data.List.TFAE
import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay
import CslibFrontier.Crypto.Computational.Encryption.EncryptThenMAC
import CslibFrontier.Crypto.Computational.LubyRackoff
import CslibFrontier.Crypto.Computational.NaorReingold.PRF
import CslibFrontier.Crypto.Computational.OneWay.LiuPass
import CslibFrontier.Crypto.Computational.OneWay.MCSP
import CslibFrontier.Crypto.Computational.OneWayToPRF
import CslibFrontier.Crypto.Computational.OneWayToSignature
import CslibFrontier.Crypto.Computational.PRGToOneWay
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.FinCases

/-!
# Uniform Minicrypt Equivalence and Complexity-Separation Atlas

This module closes the reverse link from length-preserving pseudorandom functions to
pseudorandom generators and one-way functions, unifies six characterizations of uniform Minicrypt
into a single `List.TFAE`, and wires every Minicrypt node—along with collision-resistant hashing
and deterministic-setup Decisional Diffie–Hellman—to the core symmetric/commitment primitive suite
and the Kabanets–Cai `MCSP ∉ BPP` complexity separation.

1. **Length-doubling PRG and OWF from any length-preserving PRF
   (`prfTwoBlockPRG`, `prfTwoBlockReduction`, `PseudorandomFunction.exists_pseudorandomGenerator`,
   `PseudorandomFunction.exists_oneWay`)**: for a length-preserving keyed family
   `family : List Bool → List Bool → List Bool` (`inLen = outLen = id`), `prfTwoBlockPRG family`
   evaluates `family k 0ⁿ ++ family k 1ⁿ` on every seed `k` of length `n ≥ 1`, and returns the
   single-bit pad `[false]` on the empty seed `n = 0` so that both strict expansion
   `n < max 1 (2 * n)` and length doubling `2 * n ≤ max 1 (2 * n)` hold at every seed length
   (extending the PRF-to-PRG pattern of `PseudorandomFunctionOver.toPRG` and [BonehShoup2023],
   §4.4.4, Theorem 4.8, p. 138, to the fixed-width `PseudorandomFunction` convention where
   `inLen 0 = outLen 0 = 0`). The explicit two-query oracle reduction `prfTwoBlockReduction` queries
   the function oracle at `0ⁿ` and `1ⁿ`, truncates each reply to `n` bits, and feeds the
   concatenation to the PRG distinguisher; `isOraclePPT_prfTwoBlockReduction` certifies that it is
   uniformly strict oracle PPT and `isQueryBounded_prfTwoBlockReduction` bounds it by `2` queries.
   For every `n ≥ 1`, `0ⁿ ≠ 1ⁿ` are distinct, so the PRG real and ideal games match the PRF real
   and ideal games exactly (`advantage_prfTwoBlockPRG_eq`). Applying `PseudorandomGenerator.oneWay`
   yields `OneWay (prfTwoBlockPRG family)` directly.
2. **Six-way Minicrypt equivalence (`tfae_minicrypt`)**: combines Yao's weak-to-strong
   amplification (`exists_oneWay_iff_exists_weakOneWay`, [Yao1982], [Goldreich2001]), HILL
   (`exists_oneWay_iff_exists_pseudorandomGenerator`, [HILL1999]), GGM (`OneWayToPRF`, [GGM1986])
   with the new reverse link `PseudorandomFunction.exists_pseudorandomGenerator`, Lamport's
   one-time signature equivalence (`exists_oneWay_iff_exists_oneTimeSignature`, [Lamport1979]),
   and the Liu–Pass Kolmogorov-complexity characterization
   (`exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat`, [LiuPass2020]) into one
   six-way `List.TFAE` over `minicryptCharacterizations`.
3. **Multi-hop Minicrypt primitives, complexity separation, and incoming bridges
   (`MinicryptPrimitives`, `minicrypt_consequences_of_mem`,
   `HashFamily.minicrypt_consequences`, `PrimeOrderGroupFamily.DDH.minicrypt_consequences`)**:
   any characterization in `minicryptCharacterizations` implies all six characterizations, the
   strongest symmetric/commitment primitives realized from uniform Minicrypt—a strong PRP
   (four-round Luby–Rackoff, [LubyRackoff1988]), an authenticated symmetric cipher (PRF
   Encrypt-then-MAC, [BonehShoup2023], §9.4.1, which implies `INDCCA` via
   `SymmetricCipher.AuthenticatedEncryption.indcca`), a strongly unforgeable MAC (`prfMAC`,
   [BonehShoup2023], §6.3), and a statistically binding bit commitment scheme with uniform
   `GenerableStatefulHiding` (Naor commitment, [Naor1991])—and Kabanets–Cai's separation
   `MCSP ∉ Complexity.BPP MCSP.encInstance` ([KabanetsCai2000]), which strictly implies
   `SAT ∉ BPP`, `NP ⊄ BPP`, and `P ≠ NP` via `MCSP.mem_NP`, `CookLevin.SAT_npComplete`,
   `Complexity.PolyTimeReducible.mem_BPP`, and `Complexity.P_subset_BPP`. Multi-hop bridges wire
   collision-resistant hash families (`HashFamily`, [KatzLindell2020]; covering `2n → n`
   `CompressionFamily` via `CompressionFamily.hashFamily_merkleDamgard`) and deterministic-setup
   Decisional Diffie–Hellman (`PrimeOrderGroupFamily.DDH`, [NaorReingold2004]) directly into the
   same unified conclusion.

## Main definitions

* `Cslib.Crypto.prfTwoBlockPRG`: two-block length-doubling generator built from a
  length-preserving keyed family (with single-bit padding at `n = 0`).
* `Cslib.Crypto.prfTwoBlockReduction`: explicit two-query oracle reduction from a PRG
  distinguisher to a PRF distinguisher.
* `Cslib.Crypto.minicryptCharacterizations`: the list of six equivalent uniform Minicrypt
  characterizations unified in `tfae_minicrypt`.
* `Cslib.Crypto.MinicryptPrimitives`: bundled existence of a strong PRP, an authenticated
  symmetric cipher, a SUF-CMA MAC, and a statistically binding uniformly hiding bit commitment
  scheme.

## Main results

* `Cslib.Crypto.length_prfTwoBlockPRG`, `Cslib.Crypto.computableInPolyTime_prfTwoBlockPRG`:
  output-length and polynomial-time evaluation certificates for `prfTwoBlockPRG`.
* `Cslib.Crypto.isOraclePPT_prfTwoBlockReduction`,
  `Cslib.Crypto.isQueryBounded_prfTwoBlockReduction`,
  `Cslib.Crypto.advantage_prfTwoBlockPRG_eq`: strict oracle-PPT certificate, `2`-query bound, and
  exact advantage identity for `prfTwoBlockReduction` at every `n ≥ 1`.
* `Cslib.Crypto.PseudorandomFunction.pseudorandomGenerator_prfTwoBlockPRG`,
  `Cslib.Crypto.PseudorandomFunction.exists_pseudorandomGenerator`,
  `Cslib.Crypto.PseudorandomFunction.oneWay_prfTwoBlockPRG`,
  `Cslib.Crypto.PseudorandomFunction.exists_oneWay`: every uniform `PseudorandomFunction` yields a
  length-doubling `PseudorandomGenerator` and a `OneWay` function.
* `Cslib.Crypto.tfae_minicrypt`: six-way `List.TFAE` over `minicryptCharacterizations`.
* `Cslib.Crypto.minicrypt_consequences_of_mem`: any node in `minicryptCharacterizations` implies
  all six nodes, `MinicryptPrimitives`, and `MCSP ∉ Complexity.BPP MCSP.encInstance`.
* `Cslib.Crypto.HashFamily.minicrypt_consequences`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.minicrypt_consequences`: multi-hop bridges from
  collision-resistant hashing and deterministic-setup DDH into Minicrypt, `MinicryptPrimitives`,
  and `MCSP ∉ Complexity.BPP MCSP.encInstance`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], §4.4.4 (Theorem 4.8, p. 138), §4.5, §5.4.1, §6.3, and §9.4.1.
* [O. Goldreich, *Foundations of Cryptography, Volume 1*][Goldreich2001], Chapter 2.
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986].
* [J. Håstad, R. Impagliazzo, L. Levin, M. Luby,
  *A Pseudorandom Generator from Any One-Way Function*][HILL1999].
* [V. Kabanets, J.-Y. Cai, *Circuit Minimization Problem*][KabanetsCai2000].
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Exercise 8.4 and Section 8.6.
* [L. Lamport, *Constructing Digital Signatures from a One-Way Function*][Lamport1979].
* [Y. Liu, R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  Section 3 (Theorem 3.1).
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
* [M. Naor, *Bit Commitment Using Pseudorandomness*][Naor1991].
* [M. Naor, O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004].
* [A. C. Yao, *Theory and Application of Trapdoor Functions*][Yao1982].
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Two-block PRG and OWF from a length-preserving PRF -/

/-- Two-block length-doubling generator built from a length-preserving keyed family `family`:
on the empty seed (`k.length = 0`), outputs the single-bit pad `[false]` so strict expansion
`n < max 1 (2 * n)` holds at every seed length; on any nonempty seed `k` of length `n ≥ 1`,
evaluates `family` at the two distinct `n`-bit queries `0ⁿ` and `1ⁿ` and concatenates the
outputs. -/
@[expose] def prfTwoBlockPRG (family : List Bool → List Bool → List Bool) (k : List Bool) :
    List Bool :=
  if k.length = 0 then [false]
  else family k (List.replicate k.length false) ++ family k (List.replicate k.length true)

/-- Concrete boundary witness: `prfTwoBlockPRG` maps `[]` to `[false]` (length `1`) and a
single-bit seed `[b]` to `family [b] [false] ++ family [b] [true]`. -/
private example (family : List Bool → List Bool → List Bool) (b : Bool) :
    prfTwoBlockPRG family [] = [false] ∧
      prfTwoBlockPRG family [b] = family [b] [false] ++ family [b] [true] :=
  ⟨rfl, rfl⟩

/-- On every seed `k`, `prfTwoBlockPRG family k` has exact length `max 1 (2 * k.length)` whenever
`family` is length-preserving on valid `|k|`-bit queries. -/
theorem length_prfTwoBlockPRG {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (k : List Bool) :
    (prfTwoBlockPRG family k).length = max 1 (2 * k.length) := by
  unfold prfTwoBlockPRG
  split_ifs with h0
  · simp [h0]
  · rw [List.length_append, hlength k _ (List.length_replicate),
      hlength k _ (List.length_replicate)]
    omega

/-- `prfTwoBlockPRG family` is computable in deterministic polynomial time whenever `family` is. -/
theorem computableInPolyTime_prfTwoBlockPRG {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (prfTwoBlockPRG family) encBits encBits := by
  realize_ppt [prfTwoBlockPRG]

/-- Explicit two-query PRF distinguisher built from a PRG distinguisher `D`: at parameter `n`,
queries the external function oracle at `0ⁿ` and `1ⁿ` (capping each reply at `n` bits so the
concatenated challenge length is uniformly bounded), and runs `D n` on the concatenation. -/
@[expose] def prfTwoBlockReduction (D : Distinguisher) : OracleDistinguisher :=
  fun n _ => do
    let y₀ ← List.take n <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n false)
    let y₁ ← List.take n <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), List.replicate n true)
    ProbOracleComp.sample (D n (y₀ ++ y₁))

/-- **Efficiency certificate for `prfTwoBlockReduction`**: for every uniform strict PPT PRG
distinguisher `D`, `prfTwoBlockReduction D` is uniformly strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_prfTwoBlockReduction {D : Distinguisher} (hD : IsPPT encBool D) :
    IsOraclePPT encBool (prfTwoBlockReduction D) := by
  unfold prfTwoBlockReduction
  exact IsOraclePPTOn.isOraclePPT (by realize_ppt)

/-- `prfTwoBlockReduction D` issues at most `2` external oracle queries on every input. -/
theorem isQueryBounded_prfTwoBlockReduction (D : Distinguisher) (n : ℕ) (aux : List Bool) :
    (prfTwoBlockReduction D n aux).IsQueryBounded 2 := by
  unfold prfTwoBlockReduction
  have hq (b : Bool) :
      (List.take n <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), List.replicate n b)).IsQueryBounded 1 := by
    rw [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  exact (hq false).bind fun y₀ =>
    (hq true).bind fun y₁ =>
      ProbOracleComp.IsQueryBounded.sample (D n (y₀ ++ y₁))

private theorem ofList_replicate (n : ℕ) (b : Bool) :
    BitString.ofList n (List.replicate n b) = fun _ => b := by
  funext i
  simp [BitString.ofList]

private theorem eval_prgRealGame_prfTwoBlockPRG {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (D : Distinguisher) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (prgRealGame (prfTwoBlockPRG family) D n) =
      ProbComp.eval (prfRealGame id family (prfTwoBlockReduction D) n) := by
  simp only [prgRealGame, prfRealGame, prfTwoBlockReduction, id_eq, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_sample, map_pure, pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hk : key.length = n := BitString.length_of_mem_support_uniformList hkey
  have hlen (b : Bool) : (family key (List.replicate n b)).length = n := by
    simpa only [hk] using hlength key (List.replicate n b) (by simp [hk])
  have hne : n ≠ 0 := by omega
  simp only [prfTwoBlockPRG, hk, ite_eq_right hne, prfOracle, List.length_replicate, ↓reduceIte,
    List.take_of_length_le (hlen false).le, List.take_of_length_le (hlen true).le]

private theorem eval_prgIdealGame_prfTwoBlockReduction (D : Distinguisher) {n : ℕ} (hn : 1 ≤ n) :
    ProbComp.eval (prgIdealGame (fun n => max 1 (2 * n)) D n) =
      ProbComp.eval (prfIdealGame id id (prfTwoBlockReduction D) n) := by
  let pts : Fin 2 ↪ BitString n :=
    ⟨fun i => if i = 0 then fun _ => false else fun _ => true, fun a b h => by
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd (congrFun h ⟨0, hn⟩) Bool.false_ne_true
      · exact absurd (congrFun h ⟨0, hn⟩).symm Bool.false_ne_true
      · rfl⟩
  have hmap :
      (PMF.uniformOfFintype (BitString n → BitString n)).map
          (fun table =>
            List.ofFn (table (fun _ => false)) ++ List.ofFn (table (fun _ => true))) =
        BitString.uniformList (max 1 (2 * n)) := by
    have hread := BitString.uniformOfFintype_map_readPrefixes pts (fun _ => n) (fun _ => le_rfl)
    have hsum : (∑ _ : Fin 2, n) = max 1 (2 * n) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    rw [hsum] at hread
    refine Eq.trans ?_ hread
    congr 1
    funext table
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.take_of_length_le List.length_ofFn.le]
    rfl
  simp only [prgIdealGame, prfIdealGame, prfTwoBlockReduction, id_eq, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_uniform, ProbOracleComp.run_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_sample, map_pure,
    pure_bind, randomFunctionOracle, List.length_replicate, ↓reduceIte, ofList_replicate,
    List.take_of_length_le List.length_ofFn.le]
  rw [← hmap, PMF.bind_map]
  rfl

/-- **Exact two-block advantage identity**: for every `n ≥ 1`, any PRG distinguisher `D`'s
advantage against `prfTwoBlockPRG family` equals the PRF distinguishing advantage of the
explicit two-query reduction `prfTwoBlockReduction D`. -/
theorem advantage_prfTwoBlockPRG_eq {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (D : Distinguisher) {n : ℕ} (hn : 1 ≤ n) :
    Game.advantage
        (ProbComp.eval (prgRealGame (prfTwoBlockPRG family) D n))
        (ProbComp.eval (prgIdealGame (fun n => max 1 (2 * n)) D n)) =
      Game.advantage
        (ProbComp.eval (prfRealGame id family (prfTwoBlockReduction D) n))
        (ProbComp.eval (prfIdealGame id id (prfTwoBlockReduction D) n)) := by
  rw [eval_prgRealGame_prfTwoBlockPRG hlength D hn, eval_prgIdealGame_prfTwoBlockReduction D hn]

/-- **Length-doubling PRG from any length-preserving PRF**: evaluating a uniform
`PseudorandomFunction` at `0ⁿ` and `1ⁿ` (with single-bit padding `[false]` at `n = 0`) yields a
uniform `PseudorandomGenerator` with output length `n ↦ max 1 (2 * n)`. -/
theorem PseudorandomFunction.pseudorandomGenerator_prfTwoBlockPRG
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    PseudorandomGenerator (prfTwoBlockPRG family) (fun n => max 1 (2 * n)) := by
  refine PseudorandomGenerator.of_indistinguishable
    (computableInPolyTime_prfTwoBlockPRG hfamily.polyTime)
    (length_prfTwoBlockPRG hfamily.length_eq)
    (fun n => by omega)
    fun D hD => ?_
  have hsec := hfamily.secure (prfTwoBlockReduction D) (isOraclePPT_prfTwoBlockReduction hD)
  refine negligible_of_eventually_le hsec ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [← eval_prgRealGame, ← eval_prgIdealGame (fun n => max 1 (2 * n)),
    advantage_prfTwoBlockPRG_eq hfamily.length_eq D hn]

/-- Every uniform `PseudorandomFunction` implies the existence of a uniform
`PseudorandomGenerator`. -/
theorem PseudorandomFunction.exists_pseudorandomGenerator
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    ∃ (generator : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator generator ℓ :=
  ⟨prfTwoBlockPRG family, fun n => max 1 (2 * n), hfamily.pseudorandomGenerator_prfTwoBlockPRG⟩

/-- Because `prfTwoBlockPRG family` is length-doubling (`2 * n ≤ max 1 (2 * n)` for every `n`),
it is directly a uniform `OneWay` function whenever `family` is a `PseudorandomFunction`. -/
theorem PseudorandomFunction.oneWay_prfTwoBlockPRG
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    OneWay (prfTwoBlockPRG family) :=
  hfamily.pseudorandomGenerator_prfTwoBlockPRG.oneWay fun n => le_max_right 1 (2 * n)

/-- Every uniform `PseudorandomFunction` implies the existence of a uniform `OneWay` function. -/
theorem PseudorandomFunction.exists_oneWay
    {family : List Bool → List Bool → List Bool} (hfamily : PseudorandomFunction family) :
    ∃ f : List Bool → List Bool, OneWay f :=
  ⟨prfTwoBlockPRG family, hfamily.oneWay_prfTwoBlockPRG⟩

/-! ### Six-way equivalence of Impagliazzo's Minicrypt -/

/-- The six equivalent characterizations of uniform Minicrypt unified in `tfae_minicrypt`:
weak one-way functions, strong one-way functions, pseudorandom generators, pseudorandom
functions, one-time EUF-CMA digital signature schemes, and average-case mild hardness of
polynomial-time-bounded Kolmogorov complexity. -/
abbrev minicryptCharacterizations : List Prop :=
  [ ∃ f : List Bool → List Bool, WeakOneWay f,
    ∃ f : List Bool → List Bool, OneWay f,
    ∃ (g : List Bool → List Bool) (ℓ : ℕ → ℕ), PseudorandomGenerator g ℓ,
    ∃ F : List Bool → List Bool → List Bool, PseudorandomFunction F,
    ∃ S : SignatureScheme, S.OneTimeEUFCMA,
    ∃ p : Polynomial ℕ, (∀ n, n + 1 ≤ p.eval n) ∧
      Complexity.MildlyHardOnAverage (Kolmogorov.timeBoundedNat fun n => p.eval n) ]

/-- **Six-way equivalence of uniform Minicrypt**: weak one-way functions ([Yao1982]), strong
one-way functions ([Goldreich2001]), pseudorandom generators ([HILL1999]), length-preserving
pseudorandom functions ([GGM1986], [BonehShoup2023]), one-time EUF-CMA digital signature schemes
([Lamport1979]), and average-case mild hardness of polynomial-time-bounded Kolmogorov complexity
([LiuPass2020]) are mutually equivalent. -/
theorem tfae_minicrypt : List.TFAE minicryptCharacterizations := by
  refine List.tfae_of_forall (b := ∃ f : List Bool → List Bool, OneWay f) fun P hP => ?_
  simp only [minicryptCharacterizations, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_oneWay_iff_exists_weakOneWay.symm
  · exact Iff.rfl
  · exact exists_oneWay_iff_exists_pseudorandomGenerator.symm
  · exact ⟨fun ⟨_, hF⟩ => hF.exists_oneWay, fun ⟨_, hf⟩ => hf.exists_pseudorandomFunction⟩
  · exact exists_oneWay_iff_exists_oneTimeSignature.symm
  · exact exists_oneWay_iff_exists_mildlyHardOnAverage_timeBoundedNat.symm

/-! ### Multi-hop Minicrypt primitives, complexity separation, and incoming bridges -/

/-- Bundled core symmetric-key and commitment primitives realizable in uniform Minicrypt:
a strong pseudorandom permutation (`BlockCipher.StrongPRP`), an authenticated symmetric cipher
(`SymmetricCipher.AuthenticatedEncryption`, which also implies `INDCCA` via
`SymmetricCipher.AuthenticatedEncryption.indcca`), a strongly unforgeable message authentication
code (`MACScheme.SUFCMA`), and a statistically binding bit commitment scheme with uniform
`GenerableStatefulHiding` (`GenerableBitCommitmentScheme`). -/
structure MinicryptPrimitives : Prop where
  /-- Existence of a strong pseudorandom permutation (four-round Luby–Rackoff). -/
  exists_strongPRP : ∃ E : BlockCipher, E.StrongPRP
  /-- Existence of an authenticated symmetric cipher (PRF Encrypt-then-MAC). -/
  exists_authenticatedCipher : ∃ E : SymmetricCipher, E.AuthenticatedEncryption
  /-- Existence of a strongly unforgeable MAC (`MACScheme.SUFCMA`). -/
  exists_sufCmaMAC : ∃ M : MACScheme, M.SUFCMA
  /-- Existence of a statistically binding, uniformly hiding bit commitment scheme. -/
  exists_bitCommitment : Nonempty GenerableBitCommitmentScheme

/-- **Unified multi-hop Minicrypt consequences**: any one of the six characterizations in
`minicryptCharacterizations` implies all six characterizations, the full `MinicryptPrimitives`
suite (four-round Luby–Rackoff strong PRP [LubyRackoff1988], PRF Encrypt-then-MAC authenticated
encryption [BonehShoup2023], `prfMAC` SUF-CMA MAC [BonehShoup2023], and Naor statistically binding
uniformly hiding bit commitments [Naor1991]), and Kabanets–Cai's complexity separation
`MCSP ∉ Complexity.BPP MCSP.encInstance` ([KabanetsCai2000], which strictly implies `SAT ∉ BPP`,
`NP ⊄ BPP`, and `P ≠ NP`). -/
theorem minicrypt_consequences_of_mem {P : Prop} (hP : P ∈ minicryptCharacterizations) (h : P) :
    (∀ Q ∈ minicryptCharacterizations, Q) ∧
      MinicryptPrimitives ∧
      MCSP ∉ Complexity.BPP MCSP.encInstance := by
  have hall : ∀ Q ∈ minicryptCharacterizations, Q := fun Q hQ => (tfae_minicrypt P hP Q hQ).mp h
  obtain ⟨f, hf⟩ : ∃ f : List Bool → List Bool, OneWay f := hall _ (by simp)
  obtain ⟨F, hF⟩ : ∃ F : List Bool → List Bool → List Bool, PseudorandomFunction F :=
    hall _ (by simp)
  refine ⟨hall,
    { exists_strongPRP := ⟨_, hF.strongPRP_lubyRackoff4Cipher⟩
      exists_authenticatedCipher := ⟨_, hF.authenticatedEncryption_prfEncryptThenMAC⟩
      exists_sufCmaMAC := ⟨_, hF.sufCma_prfMAC⟩
      exists_bitCommitment := hf.exists_generableBitCommitmentScheme },
    fun hM => not_pseudorandomFunction_of_MCSP_mem_BPP hM F hF⟩

/-- **Collision-resistant hash family bridge**: any uniform `HashFamily` ([KatzLindell2020],
Exercise 8.4; covering any `2n → n` `CompressionFamily` via
`CompressionFamily.hashFamily_merkleDamgard`) implies all six characterizations in
`minicryptCharacterizations`, the full `MinicryptPrimitives` suite, and
`MCSP ∉ Complexity.BPP MCSP.encInstance`. -/
theorem HashFamily.minicrypt_consequences
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H) :
    (∀ Q ∈ minicryptCharacterizations, Q) ∧
      MinicryptPrimitives ∧
      MCSP ∉ Complexity.BPP MCSP.encInstance :=
  minicrypt_consequences_of_mem (by simp) hH.exists_oneWay

/-- **Decisional Diffie–Hellman bridge**: deterministic-setup `DDH` over any polynomial-time
`PrimeOrderGroupFamily` ([NaorReingold2004]) implies all six characterizations in
`minicryptCharacterizations`, the full `MinicryptPrimitives` suite, and
`MCSP ∉ Complexity.BPP MCSP.encInstance`. -/
theorem PrimeOrderGroupFamily.DDH.minicrypt_consequences
    {F : PrimeOrderGroupFamily} {desc : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (desc n)))
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    (∀ Q ∈ minicryptCharacterizations, Q) ∧
      MinicryptPrimitives ∧
      MCSP ∉ Complexity.BPP MCSP.encInstance :=
  minicrypt_consequences_of_mem (by simp) (hDDH.exists_pseudorandomFunction hdesc)

end Cslib.Crypto
