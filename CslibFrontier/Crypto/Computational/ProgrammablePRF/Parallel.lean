/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProgrammablePRF.KeySize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.List.AllSome
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Parallel copies with a random pad (Figure 7)

The construction of Figure 7 of Ghoshal, Zhou, Shi and Peng [GhoshalZhouShiPeng2025]
(Appendix B): from a programmable PRF `P` with one output bit, run `ℓout = outLen n` independent
copies and XOR their bits with a uniform pad of `ℓout` bits. Theorem 5.3 is about this construction.
The modules on it prove two of the theorem's claims: programming correctness, and general functional
programming privacy for the families of Definition 4.1 (module docstring of `…ParallelPrivacy`),
which the results entry `parallel-pprf` registers. The theorem's key-size and running-time bounds
stay open in #12289; proved here are a key-size transfer and strict PPT. As in the paper, the
construction takes any one-bit scheme, and this file needs only the definitions of
`CslibFrontier.Crypto.Computational.ProgrammablePRF.Basic`.

## Main definitions

* `Cslib.Crypto.ProgrammablePRF.parallel P outLen`: the construction. A master key is a
  `ParallelKey` (the copies' master keys and the pad, encoded by `encParallelKey`), a programmed
  key a `ParallelProgKey` (the copies' programmed keys and the pad, encoded by
  `encParallelProgKey`). Each copy's answer is read by its first bit. To program `x` to `v`, copy
  `i` is programmed to the bit `vᵢ ⊕ padᵢ` and the pad is kept.
* `Cslib.Crypto.ProgrammablePRF.parallelSim outLen sim`: the simulator of the proof of
  Theorem 5.3 (Appendix B.2), `outLen n` independent runs of a simulator `sim` of `P` and a
  uniform pad; `isPPTOn_parallelSim` certifies it.

## Main results

* `Cslib.Crypto.ProgrammablePRF.parallel_keySizeBounded`: key sizes as a transfer from the
  one-bit scheme, toward the key-size bounds of Theorem 5.3. If its master and programmed keys
  have at most `k n` and `k' n` encoded bits, those of the construction have at most
  `outLen n · (4 k n + 3) + 1` and `outLen n · (4 k' n + 3) + 1`: per copy its key, framed as a
  list element and again inside the framed list, and a pad bit, plus one frame bit.

The other components are in `CslibFrontier.Crypto.Computational.ProgrammablePRF.ParallelCorrect`
(programming correctness), `…ParallelEfficiency` (strict PPT) and `…ParallelPrivacy` (general
functional programming privacy, for the families of Definition 4.1 and, as a step, for those that
are random-to-random in the chosen-member sense);
`…ParallelPseudorandom` proves pseudorandomness, which Corollary 5.4 uses.

## Deviations from Figure 7 and Theorem 5.3

* **Domain.** Figure 7 assumes the input domain `{0, …, n − 2}` for `n = 2^ℓin`, the domain of
  Figure 2. Here the valid points are those of the one-bit scheme (`P.valid`).
* **Failed programming.** Programming outputs `⊥` (`none`) when the programming of some copy
  does; Figure 7 leaves this case implicit.
* **Key sizes.** Theorem 5.3 states `O(ℓout · λ)` and `O(λ · ℓout · log n)` without naming the
  one-bit scheme. We read these as `ℓout` times the key sizes of Figure 2 on GGM, the scheme that
  Corollary 5.4 uses, and state the transfer for every one-bit scheme.
* **Running time.** The bound `O(ℓout · n · log n / δ²) · T_PRG(λ)` of Theorem 5.3 is stated only as
  strict PPT (`parallel_isPPT`). Both performance bounds of the theorem stay open in #12289.

## References

* [A. Ghoshal, M. Zhou, E. Shi, B. Peng, *Pseudorandom Functions with Weak Programming Privacy and
  Applications to Private Information Retrieval*][GhoshalZhouShiPeng2025], Section 5.2,
  Theorem 5.3; Appendix B, Figure 7.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace ProgrammablePRF

/-- A master key of Figure 7: one master key of the one-bit scheme per output bit, and the pad. -/
structure ParallelKey (MasterKey : Type) where
  /-- The master keys `msk₁, …, msk_ℓout` of the copies. -/
  keys : List MasterKey
  /-- The uniform pad of `ℓout` bits. -/
  pad : List Bool

/-- A programmed key of Figure 7: one programmed key of the one-bit scheme per output bit, and the
pad. -/
structure ParallelProgKey (ProgKey : Type) where
  /-- The programmed keys `sk₁, …, sk_ℓout` of the copies. -/
  keys : List ProgKey
  /-- The pad of the master key. -/
  pad : List Bool

variable {MasterKey ProgKey : Type}

/-- Encoding of `ParallelKey`: the list of master keys (`encList encMasterKey`, framed) followed by
the pad (`encBits`). -/
enc_structure encParallelKey (encMasterKey : MasterKey ↪ List Bool) :
    ParallelKey MasterKey where
  keys : (encList encMasterKey),
  pad : encBits

/-- Encoding of `ParallelProgKey`: the list of programmed keys (`encList encProgKey`, framed)
followed by the pad (`encBits`). -/
enc_structure encParallelProgKey (encProgKey : ProgKey ↪ List Bool) :
    ParallelProgKey ProgKey where
  keys : (encList encProgKey),
  pad : encBits

/-- The construction of Figure 7 ([GhoshalZhouShiPeng2025], Appendix B): `outLen n` independent
copies of the one-bit programmable PRF `P` and a uniform pad. The valid points are those of `P`
and the output at `x` has `outLen n` bits: the word of the copies' bits at `x` XORed with the pad
(each copy's answer is read by its first bit). Programming `x` to `v` programs copy `i` to the
one-bit word `[vᵢ ⊕ padᵢ]` and keeps the pad; it outputs `⊥` (`none`) when the programming of some
copy does, a case that Figure 7 leaves implicit. -/
noncomputable def parallel (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ) :
    ProgrammablePRF (ParallelKey MasterKey) (ParallelProgKey ProgKey) where
  valid := P.valid
  outLen := outLen
  gen n := do
    let keys ← OracleComp.replicate (outLen n) (P.gen n)
    let pad ← BitString.sampleList (outLen n)
    pure ⟨keys, pad⟩
  eval n msk x :=
    BitString.listXor (outLen n) [msk.keys.map (fun key => (P.eval n key x).headD false), msk.pad]
  prog n msk x v := do
    let targets := BitString.listXor (outLen n) [v, msk.pad]
    let keys ← (msk.keys.zip targets).mapM fun keyBit => P.prog n keyBit.1 x [keyBit.2]
    pure (keys.allSome.map fun keys => ⟨keys, msk.pad⟩)
  peval n sk x :=
    BitString.listXor (outLen n) [sk.keys.map (fun key => (P.peval n key x).headD false), sk.pad]
  eval_length _ _ _ _ _ := BitString.length_listXor _ _
  peval_length _ _ _ _ := BitString.length_listXor _ _

/-- The first bits at `x` of the copies with master keys `keys`: the word that `parallel` XORs
with its pad. -/
def evalBits (P : ProgrammablePRF MasterKey ProgKey) (n : ℕ) (x : List Bool)
    (keys : List MasterKey) : List Bool :=
  keys.map fun key => (P.eval n key x).headD false

/-- The first bits at `x` of the copies with programmed keys `keys`: the word that `parallel`'s
programmed evaluation XORs with its pad. -/
def pevalBits (P : ProgrammablePRF MasterKey ProgKey) (n : ℕ) (x : List Bool)
    (keys : List ProgKey) : List Bool :=
  keys.map fun key => (P.peval n key x).headD false

/-! ### Key sizes -/

section KeySize

variable (P : ProgrammablePRF MasterKey ProgKey) (outLen : ℕ → ℕ)
  {encMasterKey : MasterKey ↪ List Bool} {encProgKey : ProgKey ↪ List Bool}

/-- A master key that `parallel P outLen` can generate has `outLen n` master keys that `P` can
generate and a pad of `outLen n` bits. -/
private theorem mem_support_parallelGen {n : ℕ} {msk : ParallelKey MasterKey}
    (hmsk : msk ∈ (ProbComp.eval ((P.parallel outLen).gen n)).support) :
    msk.keys.length = outLen n ∧ (∀ key ∈ msk.keys, key ∈ (ProbComp.eval (P.gen n)).support) ∧
      msk.pad.length = outLen n := by
  simp only [parallel, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hmsk
  obtain ⟨keys, hkeys, pad, hpad, rfl⟩ := hmsk
  exact ⟨((ProbComp.mem_support_replicate_iff _ _ _).mp hkeys).1,
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hkeys).2,
    BitString.length_of_mem_support_uniformList hpad⟩

/-- **Key sizes of Figure 7 as a transfer from the one-bit scheme**, toward the key-size bullets of
Theorem 5.3 of [GhoshalZhouShiPeng2025] ("a normal key has size `O(ℓout · λ)`" and "a programmed
key has size `O(λ · ℓout · log n)`"). These are read as `ℓout` times the key sizes of the one-bit
scheme, and the bullets themselves stay open in #12289. If the one-bit scheme `P` has master
keys of at most `masterBound n` and programmed keys of at most `progBound n` encoded bits, then
`parallel P outLen` has master keys of at most `outLen n · (4 · masterBound n + 3) + 1` encoded
bits (`encParallelKey`) and programmed keys of at most `outLen n · (4 · progBound n + 3) + 1`
(`encParallelProgKey`). Each copy's key is framed twice, as a list element and inside the framed
list, and contributes one pad bit. Programming that fails (`⊥`) outputs no key, so the second bound
is about the keys `some sk` that programming outputs.

The bounds hold at every `n`, for every `outLen`, on the valid points of `P`: they are polynomial
in `n` exactly when `outLen`, `masterBound` and `progBound` are, which this theorem does not
assume. -/
theorem parallel_keySizeBounded {masterBound progBound : ℕ → ℕ} (hbit : ∀ n, P.outLen n = 1)
    (hP : P.KeySizeBounded encMasterKey encProgKey masterBound progBound) :
    (P.parallel outLen).KeySizeBounded (encParallelKey encMasterKey)
      (encParallelProgKey encProgKey) (fun n => outLen n * (4 * masterBound n + 3) + 1)
      (fun n => outLen n * (4 * progBound n + 3) + 1) where
  master n msk hmsk := by
    obtain ⟨hlen, hkeys, hpad⟩ := mem_support_parallelGen P outLen hmsk
    have hlist := length_encList_le encMasterKey msk.keys fun key hkey =>
      hP.master n key (hkeys key hkey)
    rw [hlen] at hlist
    have hring : outLen n * (4 * masterBound n + 3) =
        2 * (outLen n * (2 * masterBound n + 1)) + outLen n := by ring
    enc_len [encParallelKey_apply]
  programmed n msk hmsk x v hx _ sk hsk := by
    obtain ⟨hlen, hkeys, hpad⟩ := mem_support_parallelGen P outLen hmsk
    simp only [parallel, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hsk
    obtain ⟨keys?, hsupp, hsk⟩ := hsk
    obtain ⟨keys, hkeys?, rfl⟩ := Option.map_eq_some_iff.1 hsk.symm
    obtain rfl := List.allSome_eq_some_iff_eq_map.1 hkeys?
    have hforall := (ProbComp.mem_support_mapM_iff _ _ _).mp hsupp
    have hcount : keys.length ≤ outLen n := by
      rw [← List.length_map (f := some), ← hforall.length_eq, List.length_zip, hlen]
      exact min_le_left _ _
    have hbound : ∀ sk ∈ keys, (encProgKey sk).length ≤ progBound n := by
      intro sk hsk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hsk
      have hi' : i < (List.map some keys).length := by simpa using hi
      have hrel := hforall.get (hforall.length_eq ▸ hi') hi'
      simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map] at hrel
      exact hP.programmed n _ (hkeys _ (List.getElem_mem _)) x _ hx (by simp [hbit]) _ hrel
    have hlist := (length_encList_le encProgKey keys hbound).trans
      (Nat.mul_le_mul_right (2 * progBound n + 1) hcount)
    have hring : outLen n * (4 * progBound n + 3) =
        2 * (outLen n * (2 * progBound n + 1)) + outLen n := by ring
    enc_len [encParallelProgKey_apply]

end KeySize

/-- The simulator of the proof of Theorem 5.3 ([GhoshalZhouShiPeng2025], Section B.2): `outLen n`
independent runs of a simulator `sim` of the one-bit scheme, one per copy, and a uniform pad of
`outLen n` bits. -/
noncomputable def parallelSim (outLen : ℕ → ℕ) (sim : ℕ → ProbComp ProgKey) (n : ℕ) :
    ProbComp (ParallelProgKey ProgKey) := do
  let keys ← OracleComp.replicate (outLen n) (sim n)
  let pad ← BitString.sampleList (outLen n)
  pure ⟨keys, pad⟩

/-- `parallelSim outLen sim` is strict PPT when `sim` is and `outLen` is computable in polynomial
time from the unary parameter. -/
@[program_certificate]
theorem isPPTOn_parallelSim (outLen : ℕ → ℕ) {encProgKey : ProgKey ↪ List Bool}
    {sim : ℕ → ProbComp ProgKey} (hsim : IsPPTOn encUnary encProgKey sim)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary) :
    IsPPTOn encUnary (encParallelProgKey encProgKey) (parallelSim outLen sim) := by
  realize_ppt [parallelSim]

end ProgrammablePRF

end Cslib.Crypto
