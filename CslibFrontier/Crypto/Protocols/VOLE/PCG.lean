/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CorrelationRobust
public import CslibFrontier.Crypto.Computational.DualLPN
public import CslibFrontier.Crypto.Protocols.MPC.DPF
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# A pseudorandom correlation generator for subfield VOLE and silent random OT

A *pseudorandom correlation generator* (PCG) for subfield VOLE over `𝔽₂ ⊆ (𝔽₂)^κ` stretches two
short correlated seeds into a long VOLE correlation `w = u · Δ + v` with `u ∈ (𝔽₂)^M` and
`Δ ∈ (𝔽₂)^κ`, by local computation only. This module formalizes the construction of
[BoyleCouteauGilboaIshaiKohlScholl2019] (CRYPTO 2019, §5.1, Fig. 3; and the derived silent random
OT of §5.2, Fig. 4), built on the GGM-tree DPF of `CslibFrontier/Crypto/Protocols/MPC/DPF.lean`
(`treeDPF`) and the regular dual-LPN assumption of
`CslibFrontier/Crypto/Computational/DualLPN.lean` (`RegularCode.DualLPN`).

* **Seeds (`pcgGen`, `pcgGenWithDelta`):** Given a global key `Δ : BitString κ` and `t` blocks of
  size `2 ^ d`, each block draws a uniform offset `point : BitString d` and generates two
  `treeDPF` keys for `pointFn point Δ : BitString d → BitString κ`. The sender holds the offsets
  and party-`false` keys; the receiver holds `Δ` and the party-`true` keys.
* **Local expansion (`pcgExpand`):** The sender outputs `u m = ∑ j, H j (point j) m`
  (`pcgSenderBits`, embedded as constant `0`/`1` elements of `BitString κ`) and
  `v = H · Eval(senderKey)`; the receiver outputs `w = H · Eval(receiverKey)`. Exact
  `VOLECorrelation.Valid` holds by DPF correctness (`pcgExpand_valid_of_mem_support_withDelta`,
  `pcgExpand_valid_of_mem_support`).
* **Asymptotic security steps:** Under a length-doubling PRG, the sender's seed
  (`pcgSenderView`) is computationally indistinguishable from uniform bits
  (`pcgSenderView_indistinguishable`), and under the PRG together with `C.DualLPN`, the receiver's
  DPF keys together with `u` (`pcgReceiverView`) are indistinguishable from uniform bits
  (`pcgReceiverView_indistinguishable`), using `treeDPF_word_indistinguishable_of_sampler` and
  `ComputationallyIndistinguishable.replicate_bind`.
* **Silent random OT (`silentROTSender`, `silentROTReceiver`):** From any subfield VOLE correlation,
  `silentROT_correct` shows the receiver recovers the pad selected by its choice bit, and
  `silentROT_idealVOLE_sender_indistinguishable` reduces sender privacy on ideal uniform subfield
  VOLE correlations to `CorrelationRobust hash`.

## Scope

The security results here are intermediate steps (`#5293`, `#13167`), not the full cited theorems of
[BoyleCouteauGilboaIshaiKohlScholl2019]:

* `pcgReceiverView_indistinguishable` and `pcgSenderView_indistinguishable` treat `Δ` as a fixed
  deterministic polynomial-time family of length `n` rather than a uniformly sampled key revealed to
  the distinguisher, use a fixed efficient `RegularCode` (`RegularCode.DualLPN` with regular
  weight-`t` noise of Remark 9 rather than `HW_t` of Theorem 24), and argue key pseudorandomness
  without defining or instantiating reverse-sampleable PCGs (Definition 12).
* `silentROT_idealVOLE_sender_indistinguishable` reduces from the ideal uniform subfield VOLE
  distribution to one-bit `CorrelationRobust hash` ([IshaiKilianNissimPetrank2003], Definition 1)
  rather than `λ`-bit `𝔽₂`-correlation robustness (Definition 25, Theorem 26), and does not compose
  the PCG indistinguishability step with the hash step.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.PCGBlock`, `Cslib.Crypto.Protocols.VOLE.PCGSeeds`: block and seed
  records.
* `Cslib.Crypto.Protocols.VOLE.pcgBlockGen`, `Cslib.Crypto.Protocols.VOLE.pcgGenWithDelta`,
  `Cslib.Crypto.Protocols.VOLE.pcgGen`, `Cslib.Crypto.Protocols.VOLE.pcgExpand`: seed generation
  and local VOLE expansion.
* `Cslib.Crypto.Protocols.VOLE.pcgReceiverView`, `Cslib.Crypto.Protocols.VOLE.pcgSenderView`:
  asymptotic party view distributions on bit words.
* `Cslib.Crypto.Protocols.VOLE.silentROTSender`, `Cslib.Crypto.Protocols.VOLE.silentROTReceiver`,
  `Cslib.Crypto.Protocols.VOLE.silentROTUnchosen`,
  `Cslib.Crypto.Protocols.VOLE.silentROTOfIdealVOLEView`,
  `Cslib.Crypto.Protocols.VOLE.silentROTIdealView`: silent random OT and its ideal-VOLE
  sender-privacy views.

## Main results

* `Cslib.Crypto.Protocols.VOLE.pcgExpand_valid_of_mem_support_withDelta`,
  `Cslib.Crypto.Protocols.VOLE.pcgExpand_valid_of_mem_support`,
  `Cslib.Crypto.Protocols.VOLE.pcgExpand_subfield`: exact VOLE validity and subfield property.
* `Cslib.Crypto.Protocols.VOLE.pcgReceiverView_indistinguishable`,
  `Cslib.Crypto.Protocols.VOLE.pcgSenderView_indistinguishable`: computational indistinguishability
  of the receiver and sender views from uniform bits.
* `Cslib.Crypto.Protocols.VOLE.silentROT_correct`,
  `Cslib.Crypto.Protocols.VOLE.silentROT_idealVOLE_sender_indistinguishable`: silent random OT
  correctness and ideal-VOLE sender privacy under correlation robustness.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, pp. 489–518 (§5.1–5.2, Figs. 3–4, full version HAL `hal-03373123v1`).
* [Y. Ishai, J. Kilian, K. Nissim, E. Petrank, *Extending Oblivious Transfers
  Efficiently*][IshaiKilianNissimPetrank2003], CRYPTO 2003, §5 (Definition 1, p. 157).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability Turing.MultiTapeTM

variable {κ d t M : ℕ}

/-- One block of the seeds of `pcgGen`: a uniform offset `point` in the block and the two keys of
the GGM-tree DPF (`treeDPF`, `Out = BitString κ`) for the point function with value `Δ` at it.
The sender holds `point` and `senderKey`, the receiver holds `receiverKey`. -/
structure PCGBlock (κ d : ℕ) where
  /-- The offset of the block's error coordinate. -/
  point : BitString d
  /-- The sender's DPF key (party `false`). -/
  senderKey : DPFTreeKey κ d (BitString κ)
  /-- The receiver's DPF key (party `true`). -/
  receiverKey : DPFTreeKey κ d (BitString κ)

/-- The seeds of both parties: the receiver's global key `delta` and `t` blocks. -/
structure PCGSeeds (κ d t : ℕ) where
  /-- The receiver's global key `Δ`. -/
  delta : BitString κ
  /-- The blocks, one for each block of the regular error. -/
  blocks : Fin t → PCGBlock κ d

/-- Sample one block for the payload `Δ`. -/
@[expose] noncomputable def pcgBlockGen
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (Δ : BitString κ) : ProbComp (PCGBlock κ d) := do
  let point ← ProbComp.uniform (BitString d)
  let keys ← (treeDPF prg id).gen point Δ
  return { point, senderKey := keys.1, receiverKey := keys.2 }

/-- Seed generation for a given global key `Δ`: `t` independent blocks. -/
@[expose] noncomputable def pcgGenWithDelta
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (t : ℕ) (Δ : BitString κ) : ProbComp (PCGSeeds κ d t) := do
  let blocks ← OracleComp.replicateFin t (pcgBlockGen prg Δ)
  return { delta := Δ, blocks }

/-- **Seed generation** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 3, `Gen`, with the
regular error): a uniform global key `Δ` and `t` independent blocks. -/
@[expose] noncomputable def pcgGen
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (t : ℕ) : ProbComp (PCGSeeds κ d t) := do
  let Δ ← ProbComp.uniform (BitString κ)
  pcgGenWithDelta prg t Δ

/-- The sender's bits `u = e · H`, for the code whose column of block `j` at offset `x` is
`H j x`: the XOR over the blocks of the columns at their offsets. -/
@[expose] def pcgSenderBits (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) :
    Fin M → Bool :=
  fun m => ∑ j, H j (s.blocks j).point m

/-- Compress a `BitString κ`-valued vector on the positions with the code `H`. -/
@[expose] def pcgCompress (H : Fin t → BitString d → Fin M → Bool)
    (f : Fin t → BitString d → BitString κ) : Fin M → BitString κ :=
  fun m => ∑ j, ∑ x, if H j x m then f j x else 0

/-- **Expansion** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 3, `Expand`). The sender
computes `u = e · H` and `v = H` applied to the full-domain evaluation of its keys; the receiver
computes `w = H` applied to the evaluation of its keys. Elements of `𝔽₂` are the constant words
of `BitString κ`, so the subfield VOLE correlation is a `VOLECorrelation (BitString κ) M` whose
`u` is constant in each coordinate. -/
@[expose] noncomputable def pcgExpand
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) :
    VOLECorrelation (BitString κ) M where
  u m := fun _ => pcgSenderBits H s m
  v := pcgCompress H fun j x => (treeDPF prg id).eval false (s.blocks j).senderKey x
  delta := s.delta
  w := pcgCompress H fun j x => (treeDPF prg id).eval true (s.blocks j).receiverKey x

/-- **Correctness for a given global key**: every expansion of seeds from `pcgGenWithDelta` is a
valid VOLE correlation, for every code `H`. -/
theorem pcgExpand_valid_of_mem_support_withDelta
    {prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))}
    (H : Fin t → BitString d → Fin M → Bool) {Δ : BitString κ} {s : PCGSeeds κ d t}
    (hs : s ∈ (ProbComp.eval (pcgGenWithDelta prg t Δ)).support) :
    (pcgExpand prg H s).Valid := by
  supp_cases hs [pcgGenWithDelta] with ⟨blocks, hblocks, rfl⟩
  have hkeys (j : Fin t) : ((blocks j).senderKey, (blocks j).receiverKey) ∈
      (ProbComp.eval ((treeDPF prg id).gen (blocks j).point Δ)).support := by
    obtain ⟨blk, hblk, hj⟩ : ∃ blk, blk = blocks j ∧
        blk ∈ (ProbComp.eval (pcgBlockGen prg Δ)).support :=
      ⟨blocks j, rfl, (ProbComp.mem_support_replicateFin_iff _ _ _).mp hblocks j⟩
    supp_cases hj [pcgBlockGen] with ⟨point, keys, hk, hb⟩
    rw [← hb.symm.trans hblk]
    exact hk
  intro m
  have hsum : (pcgExpand prg H ⟨Δ, blocks⟩).v m + (pcgExpand prg H ⟨Δ, blocks⟩).w m =
      (pcgExpand prg H ⟨Δ, blocks⟩).u m * Δ := by
    calc _ = ∑ j, ∑ x, if H j x m then pointFn (blocks j).point Δ x else 0 := by
          simp only [pcgExpand, pcgCompress, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
          rw [← treeDPF_correct prg id _ _ x _ _ (hkeys j)]
          split_ifs <;> simp
      _ = ∑ j, if H j (blocks j).point m then Δ else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (blocks j).point (fun x _ hx => by simp [pointFn, hx])
            (by simp)]
          simp
      _ = _ := by
          have hmul (b c : Bool) : (if b then c else 0) = b * c := by cases b <;> cases c <;> rfl
          funext i
          simp only [pcgExpand, pcgSenderBits, Finset.sum_apply, Pi.mul_apply, Finset.sum_mul,
            ite_apply, Pi.zero_apply, hmul]
  change (pcgExpand prg H ⟨Δ, blocks⟩).w m = (pcgExpand prg H ⟨Δ, blocks⟩).u m * Δ +
    (pcgExpand prg H ⟨Δ, blocks⟩).v m
  rw [← hsum, add_comm _ ((pcgExpand prg H ⟨Δ, blocks⟩).w m), add_assoc, BitString.add_self,
    add_zero]

/-- **Correctness**: every expansion of seeds from `pcgGen` is a valid VOLE correlation, for
every code `H`. -/
theorem pcgExpand_valid_of_mem_support
    {prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool))}
    (H : Fin t → BitString d → Fin M → Bool) {s : PCGSeeds κ d t}
    (hs : s ∈ (ProbComp.eval (pcgGen prg t)).support) :
    (pcgExpand prg H s).Valid := by
  simp only [pcgGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨Δ, -, hwd⟩ := hs
  exact pcgExpand_valid_of_mem_support_withDelta H hwd

/-- Every entry of `u` in `pcgExpand` lies in `{0, 1} ⊆ BitString κ`. -/
theorem pcgExpand_subfield
    (prg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (H : Fin t → BitString d → Fin M → Bool) (s : PCGSeeds κ d t) (m : Fin M) :
    (pcgExpand prg H s).u m = 0 ∨ (pcgExpand prg H s).u m = 1 := by
  dsimp only [pcgExpand]
  cases h : pcgSenderBits H s m
  · left; rfl
  · right; rfl

/-! ### Words and the security steps -/

section Words

variable (generator : List Bool → List Bool) (C : RegularCode) (delta : ℕ → List Bool)

/-- The code `C` at parameter `n` as bits: the `m`-th bit of the column of block `j` at offset
`x`. -/
@[expose] def pcgCode (n : ℕ) :
    Fin (C.blocks n) → BitString (C.blockDepth n) → Fin (C.length n) → Bool :=
  fun j x m => (C.column n j (List.ofFn x)).getD m false

/-- The receiver's DPF key words, concatenated. -/
@[expose] def pcgReceiverKeyWord (s : PCGSeeds κ d t) : List Bool :=
  (List.ofFn fun j => encodeDPFTreeKey (s.blocks j).receiverKey).flatten

/-- The sender's seed as a word: its DPF key words, each followed by its offset. -/
@[expose] def pcgSenderSeedWord (s : PCGSeeds κ d t) : List Bool :=
  (List.ofFn fun j =>
    encodeDPFTreeKey (s.blocks j).senderKey ++ List.ofFn (s.blocks j).point).flatten

/-- The seeds at parameter `n`: DPF seed length `n`, the PRG `wordPRG generator n`, the global key
`delta n` and the blocks of the code `C`. -/
@[expose] noncomputable def pcgSeedsAt (n : ℕ) :
    ProbComp (PCGSeeds n (C.blockDepth n) (C.blocks n)) :=
  pcgGenWithDelta (wordPRG generator n) (C.blocks n) (BitString.ofList n (delta n))

/-- The receiver's seed together with the sender's output `u = e · H`, as a word. -/
@[expose] noncomputable def pcgReceiverView (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (pcgSeedsAt generator C delta n)).map fun s =>
    pcgReceiverKeyWord s ++ List.ofFn (pcgSenderBits (pcgCode C n) s)

/-- The sender's seed, as a word. -/
@[expose] noncomputable def pcgSenderView (n : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (pcgSeedsAt generator C delta n)).map pcgSenderSeedWord

/-- One block as a word: party `b`'s key word followed by a uniform offset. -/
private noncomputable def pcgUnit (b : Bool) (n : ℕ) : ProbComp (List Bool) :=
  treeDPFSampledKeyWord generator b (fun n => BitString.sampleList (C.blockDepth n))
    (fun _ r => r) (fun n _ => delta n) (fun _ r => r) n

private theorem eval_pcgUnit (hlen : ∀ w, (generator w).length = 2 * w.length + 2) (b : Bool)
    (n : ℕ) (hdelta : (delta n).length = n) :
    ProbComp.eval (pcgUnit generator C delta b n) =
      (ProbComp.eval (pcgBlockGen (d := C.blockDepth n) (wordPRG generator n)
        (BitString.ofList n (delta n)))).map fun blk =>
          let k := if b then blk.receiverKey else blk.senderKey
          encodeDPFTreeKey k ++ List.ofFn blk.point := by
  simp only [pcgUnit, treeDPFSampledKeyWord, pcgBlockGen, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform, PMF.bind_map,
    PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [Function.comp_apply, eval_treeDPFKeyWord generator hlen b (fun _ => List.ofFn x)
    (fun _ => delta n) n (C.blockDepth n) (List.length_ofFn) hdelta, BitString.ofList_ofFn]
  simp only [eval_treeDPFKeyProg, PMF.map_comp, PMF.bind_map, Function.comp_def, PMF.pure_map]

private noncomputable def pcgIdealUnit (C : RegularCode) (n : ℕ) : ProbComp (List Bool) := do
  let r ← BitString.sampleList (C.blockDepth n)
  let key ← BitString.sampleList (n + C.blockDepth n * (n + 2) + n)
  return key ++ r

private theorem eval_replicate_pcgUnit (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (b : Bool) (n : ℕ) (hdelta : (delta n).length = n) :
    ProbComp.eval (OracleComp.replicate (C.blocks n) (pcgUnit generator C delta b n)) =
      (ProbComp.eval (pcgSeedsAt generator C delta n)).map fun s =>
        List.ofFn fun j =>
          encodeDPFTreeKey (if b then (s.blocks j).receiverKey else (s.blocks j).senderKey) ++
            List.ofFn (s.blocks j).point := by
  rw [pcgSeedsAt, pcgGenWithDelta, ProbComp.eval_bind]
  simp only [ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rw [ProbComp.eval_replicate_map (eval_pcgUnit generator C delta hlen b n hdelta) (C.blocks n),
    ← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, PMF.map_comp]
  change _ = (ProbComp.eval (OracleComp.replicateFin (C.blocks n)
    (pcgBlockGen (wordPRG generator n) (BitString.ofList n (delta n))))).map _
  congr 1
  funext blks
  simp [Function.comp_def, List.map_ofFn]

private theorem eval_replicate_split (S₁ S₂ : ProbComp (List Bool)) (L : ℕ)
    (hL : ∀ k ∈ (ProbComp.eval S₂).support, k.length = L) :
    ∀ t : ℕ,
      (ProbComp.eval (OracleComp.replicate t (do
        let r ← S₁
        let k ← S₂
        return k ++ r))).map (fun bs => (bs.map (·.take L), bs.map (·.drop L))) =
      (ProbComp.eval (OracleComp.replicate t S₂)).bind fun ks =>
        (ProbComp.eval (OracleComp.replicate t S₁)).map fun rs => (ks, rs)
  | 0 => by simp
  | t + 1 => by
    have ih := eval_replicate_split S₁ S₂ L hL t
    simp only [OracleComp.replicate_succ, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm (ProbComp.eval S₁)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    have hk_len : k.length = L := hL k hk
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    rw [PMF.bind_comm (ProbComp.eval (OracleComp.replicate t S₂))]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
    trans ((ProbComp.eval (OracleComp.replicate t (do
        let r ← S₁
        let k ← S₂
        return k ++ r))).map (fun bs => (bs.map (·.take L), bs.map (·.drop L)))).map
          (fun p => (k :: p.1, x :: p.2))
    · rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext rest
      simp [List.take_left' hk_len, List.drop_left' hk_len]
    · rw [ih]
      simp [PMF.map, Function.comp_def]

private noncomputable def pcgReceiverProcess (C : RegularCode) (n : ℕ)
    (blocks : List (List Bool)) : ProbComp (List Bool) :=
  let L := n + C.blockDepth n * (n + 2) + n
  return (blocks.map (·.take L)).flatten ++ C.syndrome n (blocks.map (·.drop L))

private theorem isPPTOn_pcgReceiverProcess {C : RegularCode} (hC : C.IsEfficient) :
    IsPPTOn (encProd encUnary (encList encBits)) encBits
      (fun p => pcgReceiverProcess C p.1 p.2) := by
  have _ := hC.blockDepth
  have _ := hC.syndrome
  realize_ppt [pcgReceiverProcess]

private theorem eval_pcgReceiverProcess_real (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    (n : ℕ) (hdelta : (delta n).length = n) :
    ProbComp.eval (OracleComp.replicate (C.blocks n) (pcgUnit generator C delta true n) >>=
        pcgReceiverProcess C n) =
      pcgReceiverView generator C delta n := by
  rw [ProbComp.eval_bind, eval_replicate_pcgUnit generator C delta hlen true n hdelta, PMF.bind_map]
  simp only [pcgReceiverProcess, ProbComp.eval_pure, pcgReceiverView, PMF.map, Function.comp_def,
    ↓reduceIte]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun s _ => ?_
  have hk (j : Fin (C.blocks n)) := length_encodeDPFTreeKey (s.blocks j).receiverKey
  simp only [List.map_ofFn, Function.comp_def, C.syndrome_ofFn, pcgReceiverKeyWord]
  refine congrArg PMF.pure (congrArg₂ (· ++ ·) ?_ ?_)
  · exact congrArg List.flatten (congrArg List.ofFn (funext fun j => List.take_left' (hk j)))
  · refine congrArg List.ofFn (funext fun m => Finset.sum_congr rfl fun j _ => ?_)
    rw [List.drop_left' (hk j)]
    rfl

private theorem eval_pcgReceiverProcess_ideal (C : RegularCode) (n : ℕ) :
    ProbComp.eval (OracleComp.replicate (C.blocks n) (pcgIdealUnit C n) >>=
        pcgReceiverProcess C n) =
      (ProbComp.eval (C.syndromeSample n)).bind fun syn => ProbComp.eval (do
        let keys ← OracleComp.replicate (C.blocks n)
          (BitString.sampleList (n + C.blockDepth n * (n + 2) + n))
        return keys.flatten ++ syn) := by
  set L := n + C.blockDepth n * (n + 2) + n
  have hsplit := eval_replicate_split (BitString.sampleList (C.blockDepth n))
    (BitString.sampleList L) L (fun _ hk => BitString.length_of_mem_support_uniformList
      (by simpa only [BitString.eval_sampleList] using hk)) (C.blocks n)
  have hproc : ProbComp.eval (OracleComp.replicate (C.blocks n) (pcgIdealUnit C n) >>=
      pcgReceiverProcess C n) =
      ((ProbComp.eval (OracleComp.replicate (C.blocks n) (pcgIdealUnit C n))).map
        (fun bs => (bs.map (·.take L), bs.map (·.drop L)))).map
          (fun p => p.1.flatten ++ C.syndrome n p.2) := by
    simp [L, pcgReceiverProcess, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
  rw [hproc, show pcgIdealUnit C n = (do
      let r ← BitString.sampleList (C.blockDepth n)
      let key ← BitString.sampleList L
      return key ++ r) from rfl, hsplit, PMF.map_bind]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  simp only [RegularCode.syndromeSample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]

private theorem pcgUnit_replicate_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) {C : RegularCode}
    (hblocks : ComputableInPolyTime C.blocks encUnary encUnary)
    (hdepth : ComputableInPolyTime C.blockDepth encUnary encUnary)
    (b : Bool) {delta : ℕ → List Bool}
    (hdelta : ComputableInPolyTime delta encUnary encBits)
    (hdelta_len : ∀ n, (delta n).length = n)
    {process : ℕ → List (List Bool) → ProbComp (List Bool)}
    (hproc : IsPPTOn (encProd encUnary (encList encBits)) encBits
      (fun p => process p.1 p.2)) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (OracleComp.replicate (C.blocks n)
        (pcgUnit generator C delta b n) >>= process n))
      (fun n => ProbComp.eval (OracleComp.replicate (C.blocks n)
        (pcgIdealUnit C n) >>= process n)) := by
  have hunit := treeDPF_word_indistinguishable_of_sampler hprg b
    (depth := C.blockDepth) (sample := fun n => BitString.sampleList (C.blockDepth n))
    (point := fun _ r => r) (payload := fun n _ => delta n) (aux := fun _ r => r)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun n _ hr => BitString.length_of_mem_support_uniformList
      (by simpa only [BitString.eval_sampleList] using hr))
    (fun n _ _ => hdelta_len n)
  have horig : IsPPTOn encUnary encBits (pcgUnit generator C delta b) :=
    isPPTOn_treeDPFSampledKeyWord b hprg.polyTime
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hideal : IsPPTOn encUnary encBits (pcgIdealUnit C) := by
    realize_ppt [pcgIdealUnit]
  exact ComputationallyIndistinguishable.replicate_bind horig hideal hunit hblocks hproc

/-- Step toward [BoyleCouteauGilboaIshaiKohlScholl2019], Theorem 24 (`σ = 1`, receiver view; not
the cited result; `#5293`, `#13167`). Under a length-doubling PRG and regular dual-LPN for an
efficient code `C`, the receiver's DPF keys together with the sender's output `u = e · H` are
computationally indistinguishable from independent uniform bit strings, for any deterministic
polynomial-time global key family `delta` of length `n`.

Open gaps relative to Theorem 24 (`#5293`, `#13167`): `Δ` is a deterministic polynomial-time family
rather than uniformly sampled and revealed to the distinguisher; the code `C` is a fixed efficient
family; the dual-LPN assumption uses regular weight-`t` noise (Remark 9) rather than `HW_t`; and
reverse-sampleability (Definition 12) is not formalized. -/
theorem pcgReceiverView_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) {C : RegularCode}
    (hC : C.IsEfficient) (hLPN : C.DualLPN) {delta : ℕ → List Bool}
    (hdelta : ComputableInPolyTime delta encUnary encBits)
    (hdelta_len : ∀ n, (delta n).length = n) :
    ComputationallyIndistinguishable (pcgReceiverView generator C delta)
      (fun n => BitString.uniformList
        (C.blocks n * (n + C.blockDepth n * (n + 2) + n) + C.length n)) := by
  have hstep1 := pcgUnit_replicate_indistinguishable hprg hC.blocks hC.blockDepth true hdelta
    hdelta_len (isPPTOn_pcgReceiverProcess hC)
  have hreal_eq : (fun n => ProbComp.eval (OracleComp.replicate (C.blocks n)
      (pcgUnit generator C delta true n) >>= pcgReceiverProcess C n)) =
      pcgReceiverView generator C delta :=
    funext fun n => eval_pcgReceiverProcess_real generator C delta hprg.length_eq n (hdelta_len n)
  have hmid_eq : (fun n => ProbComp.eval (OracleComp.replicate (C.blocks n) (pcgIdealUnit C n) >>=
      pcgReceiverProcess C n)) = _ :=
    funext fun n => eval_pcgReceiverProcess_ideal C n
  rw [hreal_eq, hmid_eq] at hstep1
  have hstep2 := ComputationallyIndistinguishable.bind hLPN (process := fun n syn => do
      let keys ← OracleComp.replicate (C.blocks n)
        (BitString.sampleList (n + C.blockDepth n * (n + 2) + n))
      return keys.flatten ++ syn) (by have _ := hC.blocks; have _ := hC.blockDepth; realize_ppt)
  rw [show (fun n => (BitString.uniformList (C.length n)).bind fun syn => ProbComp.eval (do
      let keys ← OracleComp.replicate (C.blocks n)
        (BitString.sampleList (n + C.blockDepth n * (n + 2) + n))
      return keys.flatten ++ syn)) =
      fun n => BitString.uniformList
        (C.blocks n * (n + C.blockDepth n * (n + 2) + n) + C.length n) from funext fun n => by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    trans ((ProbComp.eval (OracleComp.replicate (C.blocks n)
        (BitString.sampleList (n + C.blockDepth n * (n + 2) + n)))).map List.flatten).bind
        fun left => (BitString.uniformList (C.length n)).map (left ++ ·)
    · simp [PMF.map, PMF.bind_bind, Function.comp_def]
    · rw [ProbComp.eval_replicate_sampleList_flatten, ← BitString.uniformList_add]] at hstep2
  exact hstep1.trans hstep2

/-- Step toward [BoyleCouteauGilboaIshaiKohlScholl2019], Theorem 24 (sender seed; not the cited
result; `#5293`, `#13167`). Under a length-doubling PRG and polynomial-time block schedules
`C.blocks` and `C.blockDepth`, the sender's seed (its `t` DPF keys and noise offsets) is
computationally indistinguishable from uniform bits, and in particular hides the global key `delta`
across any two efficient length-`n` families.

Open gaps relative to Theorem 24 (`#5293`, `#13167`): `Δ` is a deterministic polynomial-time family
rather than uniformly sampled, and reverse-sampleability (Definition 12) is not formalized. -/
theorem pcgSenderView_indistinguishable {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) {C : RegularCode}
    (hblocks : ComputableInPolyTime C.blocks encUnary encUnary)
    (hdepth : ComputableInPolyTime C.blockDepth encUnary encUnary) {delta : ℕ → List Bool}
    (hdelta : ComputableInPolyTime delta encUnary encBits)
    (hdelta_len : ∀ n, (delta n).length = n) :
    ComputationallyIndistinguishable (pcgSenderView generator C delta)
      (fun n => BitString.uniformList
        (C.blocks n * (n + C.blockDepth n * (n + 2) + n + C.blockDepth n))) := by
  have hproc : IsPPTOn (encProd encUnary (encList encBits)) encBits
      (fun p : ℕ × List (List Bool) => (pure p.2.flatten : ProbComp (List Bool))) := by
    realize_ppt
  have hrep := pcgUnit_replicate_indistinguishable hprg hblocks hdepth false hdelta hdelta_len
    (process := fun _ bs => pure bs.flatten) hproc
  have hreal_eq : (fun n => ProbComp.eval (OracleComp.replicate (C.blocks n)
      (pcgUnit generator C delta false n) >>= fun bs => pure bs.flatten)) =
      pcgSenderView generator C delta := by
    funext n
    rw [ProbComp.eval_bind, eval_replicate_pcgUnit generator C delta hprg.length_eq false n
      (hdelta_len n), PMF.bind_map]
    simp only [pcgSenderView, ProbComp.eval_pure, PMF.map, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hideal_unit : ∀ n, ProbComp.eval (pcgIdealUnit C n) =
      BitString.uniformList (n + C.blockDepth n * (n + 2) + n + C.blockDepth n) := fun n => by
    simp only [pcgIdealUnit, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    rw [PMF.bind_comm]
    simpa [PMF.map, Function.comp_def] using
      (BitString.uniformList_add (n + C.blockDepth n * (n + 2) + n) (C.blockDepth n)).symm
  have hideal_eq : (fun n => ProbComp.eval (OracleComp.replicate (C.blocks n)
      (pcgIdealUnit C n) >>= fun bs => pure bs.flatten)) =
      fun n => BitString.uniformList
        (C.blocks n * (n + C.blockDepth n * (n + 2) + n + C.blockDepth n)) := by
    funext n
    rw [ProbComp.eval_bind]
    have hcongr := ProbComp.eval_replicate_congr
      ((hideal_unit n).trans (BitString.eval_sampleList _).symm) (C.blocks n)
    simp only [ProbComp.eval_pure]
    change ((ProbComp.eval (OracleComp.replicate (C.blocks n) (pcgIdealUnit C n))).map
      List.flatten) = _
    rw [hcongr, ProbComp.eval_replicate_sampleList_flatten]
  rwa [hreal_eq, hideal_eq] at hrep

end Words

/-! ### Silent random OT from subfield VOLE -/

section SilentROT

/-- The silent ROT sender, holding the VOLE receiver's `(Δ, w)`, outputs the pads
`(Hcr m (w m), Hcr m (w m + Δ))` ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 4). -/
@[expose] def silentROTSender {L : Type} (Hcr : Fin M → BitString κ → L)
    (c : VOLECorrelation (BitString κ) M) : Fin M → L × L :=
  fun m => (Hcr m (c.w m), Hcr m (c.w m + c.delta))

/-- The silent ROT receiver, holding the VOLE sender's `(u, v)`, outputs `Hcr m (v m)`, the pad
selected by its choice bit `u m` ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 4). -/
@[expose] def silentROTReceiver {L : Type} (Hcr : Fin M → BitString κ → L)
    (c : VOLECorrelation (BitString κ) M) : Fin M → L :=
  fun m => Hcr m (c.v m)

/-- The pad the receiver did not choose. -/
@[expose] def silentROTUnchosen {L : Type} (Hcr : Fin M → BitString κ → L)
    (c : VOLECorrelation (BitString κ) M) : Fin M → L :=
  fun m => if c.u m = 1 then (silentROTSender Hcr c m).1 else (silentROTSender Hcr c m).2

/-- **Silent ROT correctness** ([BoyleCouteauGilboaIshaiKohlScholl2019], Fig. 4): for every valid
VOLE correlation whose `u` coordinates lie in `{0, 1} ⊆ BitString κ` (such as `pcgExpand`), the
receiver obtains the pad indexed by its choice bit. -/
theorem silentROT_correct {L : Type} (Hcr : Fin M → BitString κ → L)
    {c : VOLECorrelation (BitString κ) M} (hc : c.Valid)
    (hsub : ∀ m, c.u m = 0 ∨ c.u m = 1) (m : Fin M) :
    silentROTReceiver Hcr c m =
      if c.u m = 1 then (silentROTSender Hcr c m).2 else (silentROTSender Hcr c m).1 := by
  simp only [silentROTReceiver, silentROTSender, hc m]
  by_cases h1 : c.u m = 1
  · simp [h1, add_comm c.delta, add_assoc]
  · rcases hsub m with h0 | h1'
    · simp only [h1, ↓reduceIte]
      rw [h0, zero_mul, zero_add]
    · exact absurd h1' h1

/-- The unchosen pad equals `Hcr m (c.v m + c.delta)` whenever the VOLE correlation is valid and
its `u` coordinates lie in `{0, 1}`. -/
theorem silentROTUnchosen_eq {L : Type} (Hcr : Fin M → BitString κ → L)
    {c : VOLECorrelation (BitString κ) M} (hc : c.Valid)
    (hsub : ∀ m, c.u m = 0 ∨ c.u m = 1) (m : Fin M) :
    silentROTUnchosen Hcr c m = Hcr m (c.v m + c.delta) := by
  simp only [silentROTUnchosen, silentROTSender, hc m]
  by_cases h1 : c.u m = 1
  · simp [h1, add_comm]
  · rcases hsub m with h0 | h1'
    · simp only [h1, ↓reduceIte]
      rw [h0, zero_mul, zero_add]
    · exact absurd h1' h1

/-- The receiver's view in silent ROT when the subfield VOLE correlation is sampled from the ideal
uniform distribution rather than `pcgGen`/`pcgExpand`: `(u, v)` together with the unchosen pads
`Hcr m (v m + Δ)`. -/
@[expose] noncomputable def silentROTOfIdealVOLEView (hash : List Bool → Bool) (m : ℕ → ℕ)
    (n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (BitString (m n))).bind fun u =>
    (PMF.uniformOfFintype (Fin (m n) → BitString n)).bind fun v =>
      (PMF.uniformOfFintype (BitString n)).map fun delta =>
        List.ofFn u ++ CorrelationRobust.inputsWord n (m n) v ++
          List.ofFn (silentROTUnchosen (CorrelationRobust.atLevel hash n (m n))
            (voleSample (fun j _ => u j) v delta))

/-- The ideal counterpart: the receiver's view `(u, v)` with independent uniform bits in place of
the unchosen pads. -/
@[expose] noncomputable def silentROTIdealView (m : ℕ → ℕ) (n : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (BitString (m n))).bind fun u =>
    (PMF.uniformOfFintype (Fin (m n) → BitString n)).bind fun v =>
      (BitString.uniformList (m n)).map fun r =>
        List.ofFn u ++ CorrelationRobust.inputsWord n (m n) v ++ r

private noncomputable def silentROTCRReduction (m : ℕ → ℕ) (D : Distinguisher) :
    CorrelationRobust.Distinguisher m :=
  fun k p => do
    let u ← BitString.sampleList (m k)
    D k (u ++ CorrelationRobust.inputsWord k (m k) p.1 ++ List.ofFn p.2)

private theorem isPPT_silentROTCRReduction {m : ℕ → ℕ} {D : Distinguisher}
    (hD : IsPPT encBool D) :
    CorrelationRobust.Distinguisher.IsPPT (silentROTCRReduction m D) := by
  have _ : ComputableInPolyTime (fun x : CorrelationRobust.Input m => x.level)
      (CorrelationRobust.encInput m) encUnary :=
    CorrelationRobust.encInput_level_polyTime m .id'
  have _ : ComputableInPolyTime
      (fun x : CorrelationRobust.Input m =>
        CorrelationRobust.inputsWord x.level (m x.level) x.inputs)
      (CorrelationRobust.encInput m) encBits :=
    (CorrelationRobust.encInput_inputs_polyTime m .id').of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime
      (fun x : CorrelationRobust.Input m => List.ofFn x.outputs)
      (CorrelationRobust.encInput m) encBits :=
    (CorrelationRobust.encInput_outputs_polyTime m .id').of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x : CorrelationRobust.Input m => m x.level)
      (CorrelationRobust.encInput m) encUnary := by
    have hlen : (fun x : CorrelationRobust.Input m => m x.level) =
        fun x => (List.ofFn x.outputs).length := funext fun x => by simp
    rw [hlen]
    realize_ppt
  have _ := hD.on
  dsimp only [CorrelationRobust.Distinguisher.IsPPT]
  realize_ppt [silentROTCRReduction]

/-- Ideal-VOLE step toward [BoyleCouteauGilboaIshaiKohlScholl2019], Theorem 26 (not the cited
result; `#5293`, `#13167`). On an ideal uniform subfield VOLE correlation of polynomially bounded
batch size `m n`, if `hash` is correlation robust then the receiver's view `(u, v)` together with
the unchosen pads is computationally indistinguishable from `(u, v)` with uniform bits.

Open gaps relative to Theorem 26 (`#5293`, `#13167`): correlations are drawn from the ideal uniform
subfield VOLE distribution rather than `pcgGen`/`pcgExpand`, and one-bit `CorrelationRobust hash`
([IshaiKilianNissimPetrank2003], Definition 1) is used instead of `λ`-bit `𝔽₂`-correlation
robustness (Definition 25). -/
theorem silentROT_idealVOLE_sender_indistinguishable {hash : List Bool → Bool}
    (hCR : CorrelationRobust hash) {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    ComputationallyIndistinguishable (silentROTOfIdealVOLEView hash m) (silentROTIdealView m) := by
  intro D hD
  have hneg := hCR.secure m hm (silentROTCRReduction m D) (isPPT_silentROTCRReduction hD)
  have hreal (k : ℕ) : distinguishingGame (silentROTOfIdealVOLEView hash m k) (D k) =
      CorrelationRobust.realGame (CorrelationRobust.atLevel hash k (m k))
        (silentROTCRReduction m D k) := by
    have hun (u : BitString (m k)) (v : Fin (m k) → BitString k) (delta : BitString k) :
        silentROTUnchosen (CorrelationRobust.atLevel hash k (m k))
          (voleSample (fun j _ => u j) v delta) =
          fun j => CorrelationRobust.atLevel hash k (m k) j (v j + delta) := funext fun j =>
      silentROTUnchosen_eq _ (valid_voleSample _ _ _)
        (fun i => by simp only [voleSample_u]; cases u i <;> [left; right] <;> rfl) j
    simp only [silentROTOfIdealVOLEView, distinguishingGame_eq_bind, CorrelationRobust.realGame,
      silentROTCRReduction, ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList,
      BitString.uniformList, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, hun]
    pmf_swap
  have hideal (k : ℕ) : distinguishingGame (silentROTIdealView m k) (D k) =
      CorrelationRobust.idealGame (silentROTCRReduction m D k) := by
    simp only [silentROTIdealView, distinguishingGame_eq_bind, CorrelationRobust.idealGame,
      silentROTCRReduction, ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList,
      BitString.uniformList, PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
    pmf_swap
  simpa only [hreal, hideal] using hneg

end SilentROT

end Cslib.Crypto.Protocols.VOLE
