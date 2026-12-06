/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.BlumGoldwasser
public import CslibFrontier.Crypto.Computational.RabinFactoring
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF

/-!
# Blum–Goldwasser encryption on binary words

This module instantiates the Goldreich–Levin inner-product variant of Blum–Goldwasser public-key
encryption (`CslibFrontier/Crypto/Computational/BlumGoldwasser.lean`) on binary words over a
Blum-modulus generator `gen : ℕ → ProbComp BlumDesc`:

* `keyGen gen` draws `d ← gen n` and outputs public key `N = d.p * d.q` and secret key
  `⟨d.p, d.q⟩`.
* `encrypt n pk m` draws `r < N` from `n + |N|` fair coins via `ProbComp.sampleModNat`, replaces
  a non-unit by `1` (`unitOrOne`), draws a uniform `|N|`-bit Goldreich–Levin mask `mask`, and runs
  `bgStream N mask (powMod N s₀ 2) m` to produce `(finalState, ctBits)`, encoding
  `(mask, finalState, ctBits)` as a single bit word.
* `decrypt sk ct` recovers `s₁ = finalState ^ (u ^ k % t) mod N` (where `t = blumOrder p q`,
  `u = blumSqrtExp p q`, `k = ctBits.length`) and re-runs `bgStream N mask s₁ ctBits`.

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.encBlumDesc`: binary encoding of `BlumDesc` as `(p, q)`.
* `Cslib.Crypto.BlumGoldwasser.bgStream`, `Cslib.Crypto.BlumGoldwasser.decryptNat`: elementary
  stream encryption/decryption on natural numbers and bit lists.
* `Cslib.Crypto.BlumGoldwasser.keyGen`, `Cslib.Crypto.BlumGoldwasser.encrypt`,
  `Cslib.Crypto.BlumGoldwasser.decrypt`: the word-level Blum–Goldwasser scheme.

## Main results

* `Cslib.Crypto.BlumGoldwasser.computableInPolyTime_bgStream`: polynomial-time certificate for
  the iterated squaring and inner-product stream over arbitrary message lengths.
* `Cslib.Crypto.BlumGoldwasser.isPPTOn_keyGen`, `Cslib.Crypto.BlumGoldwasser.isPPTOn_encrypt`,
  `Cslib.Crypto.BlumGoldwasser.computableInPolyTime_decrypt`: strict-PPT and polynomial-time
  certificates for the word-level scheme.
* `Cslib.Crypto.BlumGoldwasser.decrypt_encrypt`: perfect correctness for every key pair in the
  support of `keyGen gen n` and every bit-word message `m : List Bool`.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
  (inner-product hard-core bit used here in place of Blum–Goldwasser's LSB extraction).
* Context: Goldreich–Levin inner-product mask variant of M. Blum and S. Goldwasser, *An Efficient
  Probabilistic Public-Key Encryption Scheme Which Hides All Partial Information*, CRYPTO 1984 (as
  in `CslibFrontier/Crypto/Computational/BlumGoldwasser.lean`).
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM

/-! ### Encoding of Blum modulus descriptions -/

/-- Binary encoding of a `BlumDesc` as its prime-factor pair `(p, q)`. -/
@[expose] def encBlumDesc : BlumDesc ↪ List Bool where
  toFun d := encProd encNat encNat (d.p, d.q)
  inj' d₁ d₂ h := by
    have hpair := (encProd encNat encNat).injective h
    exact BlumDesc.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

private theorem computableInPolyTime_blumDesc_pair :
    ComputableInPolyTime (fun d : BlumDesc => (d.p, d.q)) encBlumDesc (encProd encNat encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### Elementary stream arithmetic -/

/-- One step of the Blum–Goldwasser stream: emit `bit ^^ listDot mask s.bits` onto the reversed
output accumulator and square `s` modulo `N` via `powMod N s 2`. -/
@[expose] def bgStreamStep (par : ℕ × List Bool) (acc : ℕ × List Bool) (bit : Bool) :
    ℕ × List Bool :=
  (powMod par.1 acc.1 2, (bit ^^ listDot par.2 acc.1.bits) :: acc.2)

/-- Iterated Blum–Goldwasser stream: starting from state `s` and message `m`, returns
`(finalState, maskedBits)` where `finalState` is `s` squared `m.length` times modulo `N` and
`maskedBits[i] = m[i] ^^ listDot mask (s_i.bits)`. -/
@[expose] def bgStream (N : ℕ) (mask : List Bool) (s : ℕ) (m : List Bool) : ℕ × List Bool :=
  let res := m.foldl (bgStreamStep (N, mask)) (s, [])
  (res.1, res.2.reverse)

/-- Natural-number Blum–Goldwasser decryption given Blum primes `(p, q)` and ciphertext
components `(mask, finalState, ctBits)`. -/
@[expose] def decryptNat (p q : ℕ) (mask : List Bool) (finalState : ℕ)
    (ctBits : List Bool) : List Bool :=
  let N := p * q
  let t := blumOrder p q
  let u := blumSqrtExp p q
  let v := powMod t u ctBits.length
  let s₁ := powMod N finalState v
  (bgStream N mask s₁ ctBits).2

/-- `bgStream` on the empty message leaves the state unchanged and outputs `[]`. -/
@[simp]
theorem bgStream_nil (N : ℕ) (mask : List Bool) (s : ℕ) :
    bgStream N mask s [] = (s, []) := by
  rfl

/-- Cons recurrence for `bgStream`. -/
theorem bgStream_cons (N : ℕ) (mask : List Bool) (s : ℕ) (b : Bool) (m : List Bool) :
    bgStream N mask s (b :: m) =
      let rest := bgStream N mask (powMod N s 2) m
      (rest.1, (b ^^ listDot mask s.bits) :: rest.2) := by
  have hfold : ∀ (l : List Bool) (st : ℕ) (acc : List Bool),
      l.foldl (bgStreamStep (N, mask)) (st, acc) =
        let res := l.foldl (bgStreamStep (N, mask)) (st, [])
        (res.1, res.2 ++ acc) := by
    intro l
    induction l with
    | nil => intro st acc; simp
    | cons x xs ih =>
      intro st acc
      simp only [List.foldl_cons, bgStreamStep]
      rw [ih, ih (powMod N st 2) [x ^^ listDot mask st.bits], List.append_assoc,
        List.singleton_append]
  simp only [bgStream, List.foldl_cons, bgStreamStep]
  rw [hfold m (powMod N s 2) [b ^^ listDot mask s.bits]]
  simp

/-- Length of the output bit list of `bgStream` equals the message length. -/
@[simp]
theorem bgStream_snd_length (N : ℕ) (mask : List Bool) (s : ℕ) (m : List Bool) :
    (bgStream N mask s m).2.length = m.length := by
  induction m generalizing s with
  | nil => rfl
  | cons b m ih =>
    simp only [bgStream_cons, List.length_cons, ih]

/-- `bgStream` on a unit state `s : (ZMod N)ˣ` tracks `bgState N s` and `bgPadBit N mask`. -/
theorem bgStream_eq_bgState {N : ℕ} [NeZero N] (mask : List Bool) (s : (ZMod N)ˣ)
    (m : List Bool) :
    bgStream N mask (s : ZMod N).val m =
      ((bgState N s m.length : ZMod N).val,
        List.ofFn fun i : Fin m.length =>
          xor (m.get i) (bgPadBit N mask (bgState N s i.val))) := by
  have hN0 : N ≠ 0 := NeZero.ne N
  induction m generalizing s with
  | nil =>
    simp [bgStream, bgState]
  | cons b m ih =>
    have hsq : powMod N (s : ZMod N).val 2 = ((s ^ 2 : (ZMod N)ˣ) : ZMod N).val := by
      rw [powMod_of_ne_zero hN0, Units.val_pow_eq_pow_val, ← ZMod.val_natCast, Nat.cast_pow,
        ZMod.natCast_zmod_val]
    have hstep : ∀ j : ℕ, bgState N (s ^ 2) j = bgState N s (j + 1) := fun j => by
      induction j with
      | zero => rfl
      | succ j ihj => simp only [bgState, ihj]
    rw [bgStream_cons, hsq, ih (s ^ 2)]
    refine Prod.ext (by simp only [List.length_cons, hstep]) ?_
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_ofFn, bgState, bgPadBit,
        List.get_eq_getElem]
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn, List.get_eq_getElem, hstep]

/-- Correctness of `decryptNat`: for any Blum modulus `N = p * q`, mask `mask`, unit seed
`s₀ : (ZMod (p * q))ˣ`, and message `m : List Bool`, `decryptNat` recovers `m`. -/
theorem decryptNat_bgStream {p q : ℕ} (h : IsBlumModulus p q) (mask : List Bool)
    (s₀ : (ZMod (p * q))ˣ) (m : List Bool) :
    let res := bgStream (p * q) mask (powMod (p * q) (s₀ : ZMod (p * q)).val 2) m
    decryptNat p q mask res.1 res.2 = m := by
  have hN0 : p * q ≠ 0 := Nat.mul_ne_zero h.1.1.ne_zero h.2.1.1.ne_zero
  have : NeZero (p * q) := ⟨hN0⟩
  have ht0 : blumOrder p q ≠ 0 := (blum_sq_inv_explicit h).1.pos.ne'
  have hs1 : powMod (p * q) (s₀ : ZMod (p * q)).val 2 =
      ((bgState (p * q) s₀ 1 : (ZMod (p * q))ˣ) : ZMod (p * q)).val := by
    rw [powMod_of_ne_zero hN0, bgState, bgState, Units.val_pow_eq_pow_val, ← ZMod.val_natCast,
      Nat.cast_pow, ZMod.natCast_zmod_val]
  have hst : ∀ j : ℕ, bgState (p * q) (bgState (p * q) s₀ 1) j = bgState (p * q) s₀ (j + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change bgState (p * q) (bgState (p * q) s₀ 1) j ^ 2 = bgState (p * q) s₀ (j + 1) ^ 2
      rw [ih]
  intro res
  have hres : res = ((bgState (p * q) s₀ (m.length + 1) : ZMod (p * q)).val,
      List.ofFn fun i : Fin m.length =>
        xor (m.get i) (bgPadBit (p * q) mask (bgState (p * q) s₀ (i.val + 1)))) := by
    simp only [res, hs1, bgStream_eq_bgState, hst]
  have hrec : powMod (p * q) (bgState (p * q) s₀ (m.length + 1) : ZMod (p * q)).val
      (powMod (blumOrder p q) (blumSqrtExp p q) m.length) =
      ((bgState (p * q) s₀ 1 : (ZMod (p * q))ˣ) : ZMod (p * q)).val := by
    rw [powMod_of_ne_zero ht0, powMod_of_ne_zero hN0, ← ZMod.val_natCast, Nat.cast_pow,
      ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, bgState_recover_s1 h s₀]
  simp only [decryptNat, hres, List.length_ofFn, hrec, bgStream_eq_bgState, hst]
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]
  cases m[j] <;> cases bgPadBit (p * q) mask (bgState (p * q) s₀ (j + 1)) <;> rfl

/-! ### The scheme on binary words -/

/-- **Blum–Goldwasser key generation** over a Blum-modulus generator `gen`: draw `d ← gen n` and
output public key `N = d.p * d.q` and secret key `⟨d.p, d.q⟩`. -/
@[expose] noncomputable def keyGen (gen : ℕ → ProbComp BlumDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (encNat d.modulus, encProd encNat encNat (d.p, d.q))

/-- **Blum–Goldwasser encryption** of `m : List Bool` under public key `pk = N`: sample `r < N`
from `n + |N|` fair coins, replace non-units by `1`, sample a uniform `|N|`-bit mask, run
`bgStream N mask (powMod N s₀ 2) m`, and encode `(mask, finalState, ctBits)`. -/
@[expose] noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : List Bool) :
    ProbComp (List Bool) := do
  let N := ofBits pk
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  let mask ← BitString.sampleList (encNat N).length
  let s₀ := unitOrOne N r
  let res := bgStream N mask (powMod N s₀ 2) m
  return encProd encBits (encProd encNat encBits) (mask, res.1, res.2)

/-- **Blum–Goldwasser decryption** of `ct = ⟨mask, ⟨finalState, ctBits⟩⟩` under secret key
`sk = ⟨p, q⟩`. -/
@[expose] def decrypt (sk ct : List Bool) : List Bool :=
  let p := ofBits (undelimit sk)
  let q := ofBits (dropDelimited sk)
  let mask := undelimit ct
  let rest := dropDelimited ct
  let finalState := ofBits (undelimit rest)
  let ctBits := dropDelimited rest
  decryptNat p q mask finalState ctBits

/-! ### Polynomial-time and strict-PPT certificates -/

/-- Length bound on the accumulator of `bgStream`: the state stays below `max s N` and the
accumulated bit list grows by one bit per iteration. -/
private theorem bgStream_foldl_length_le (N : ℕ) (mask : List Bool) (s : ℕ) (m : List Bool) :
    ∀ i ≤ m.length,
      (encProd encNat encBits ((m.take i).foldl (bgStreamStep (N, mask)) (s, []))).length ≤
        2 * ((encNat s).length + (encNat N).length + 1) + 2 + m.length := by
  intro i hi
  have hval : ∀ (l : List Bool),
      (encNat (l.foldl (bgStreamStep (N, mask)) (s, [])).1).length ≤
        (encNat s).length + (encNat N).length + 1 := by
    intro l
    cases l using List.reverseRecOn with
    | nil => simp; omega
    | append_singleton l b =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bgStreamStep]
      by_cases hN : N = 0
      · simp [powMod, hN, encNat_apply]
      · have hle : powMod N (l.foldl (bgStreamStep (N, mask)) (s, [])).1 2 ≤ N := by
          rw [powMod_of_ne_zero hN]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hN)).le
        have hsz : (encNat (powMod N (l.foldl (bgStreamStep (N, mask)) (s, [])).1 2)).length ≤
            (encNat N).length := by
          simp only [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size hle
        dsimp only
        omega
  have hlen : ((m.take i).foldl (bgStreamStep (N, mask)) (s, [])).2.length = i := by
    have haux : ∀ (l : List Bool),
        (l.foldl (bgStreamStep (N, mask)) (s, [])).2.length = l.length := by
      intro l
      induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton l b ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bgStreamStep]
        simp [ih]
    rw [haux, List.length_take, Nat.min_eq_left hi]
  rw [length_encProd, encBits_apply, hlen]
  have hv := hval (m.take i)
  omega

/-- `bgStream` is computable in polynomial time for arbitrary message bit lists. -/
theorem computableInPolyTime_bgStream {α : Type} {input : α ↪ List Bool}
    {N s : α → ℕ} {mask m : α → List Bool}
    (hN : ComputableInPolyTime N input encNat)
    (hmask : ComputableInPolyTime mask input encBits)
    (hs : ComputableInPolyTime s input encNat)
    (hm : ComputableInPolyTime m input encBits) :
    ComputableInPolyTime (fun a => bgStream (N a) (mask a) (s a) (m a))
      input (encProd encNat encBits) := by
  let EP := encProd encNat encBits
  let ES := encProd EP EP
  let ET := encProd ES encBool
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List Bool)) × Bool =>
        bgStreamStep q.1.1 q.1.2 q.2) ET EP := by
    unfold bgStreamStep
    have hq1 := ComputableInPolyTime.fst ES encBool
    have hbit := ComputableInPolyTime.snd ES encBool
    have hpar := (ComputableInPolyTime.fst EP EP).comp hq1
    have hacc := (ComputableInPolyTime.snd EP EP).comp hq1
    have hN' := (ComputableInPolyTime.fst encNat encBits).comp hpar
    have hmask' := (ComputableInPolyTime.snd encNat encBits).comp hpar
    have hs' := (ComputableInPolyTime.fst encNat encBits).comp hacc
    have hout' := (ComputableInPolyTime.snd encNat encBits).comp hacc
    have hsq := computableInPolyTime_powMod hN' hs' (.const 2)
    have hdot : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × (ℕ × List Bool)) × Bool =>
          listDot q.1.1.2 q.1.2.1.bits) ET encBool :=
      ComputableInPolyTime.bitsListDot hmask'
        (by simpa only [encNat_apply, Function.comp_def] using hs'.encoding_comp)
    exact hsq.prod (ComputableInPolyTime.bitsCons
      (ComputableInPolyTime.bool_xor.comp (hbit.prod hdot)) hout')
  have hbound : PolyBounded (fun a => (input a).length) (fun a =>
      2 * ((encNat (s a)).length + (encNat (N a)).length + 1) + 2 + (m a).length) := by
    have h1 := hs.polyBounded_length
    have h2 := hN.polyBounded_length
    have h3 : PolyBounded (fun a => (input a).length) (fun a => (m a).length) := by
      simpa only [encBits_apply] using hm.polyBounded_length
    exact (((PolyBounded.const 2).mul ((h1.add h2).add (PolyBounded.const 1))).add
      (PolyBounded.const 2)).add h3
  have hfold := ComputableInPolyTime.foldlWith (encP := EP) (encA := encBool) (encL := encBits)
    (encB := EP) (hN.prod hmask) hm (hs.prod (.const [])) hstep hbound
    (fun a i hi => bgStream_foldl_length_le (N a) (mask a) (s a) (m a) i hi)
  exact ((ComputableInPolyTime.fst encNat encBits).comp hfold).prod
    (ComputableInPolyTime.bitsReverse.comp ((ComputableInPolyTime.snd encNat encBits).comp hfold))

/-- `keyGen gen` is uniform strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp BlumDesc}
    (hgen : IsPPTOn encUnary encBlumDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  unfold keyGen
  have hd := computableInPolyTime_blumDesc_pair.comp (.snd encUnary encBlumDesc)
  have hN : ComputableInPolyTime (fun x : ℕ × BlumDesc => x.2.modulus)
      (encProd encUnary encBlumDesc) encNat := .binary_mul' hd.fst' hd.snd'
  exact hgen.bind_with (hN.encoding_comp.prod hd.encoding_comp).isPPTOn

/-- `encrypt` is uniform strict PPT over arbitrary bit-word messages. -/
theorem isPPTOn_encrypt :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  unfold encrypt
  let E := encProd encUnary (encProd encBits encBits)
  let ER := encProd E encNat
  let EM := encProd ER encBits
  have hp1 := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have hp2 := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hN : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => ofBits x.2.1) E encNat :=
    ComputableInPolyTime.bitsToNat.comp' hp2.fst'
  have hlenN : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => (encNat (ofBits x.2.1)).length) E encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp hN
  have hwidth := hp1.unary_add' hlenN
  have hER1 := ComputableInPolyTime.fst E encNat
  have hEM1 := ComputableInPolyTime.fst ER encBits
  have hE_M := hER1.comp hEM1
  have hN_M := hN.comp hE_M
  have hm_M := hp2.snd'.comp hE_M
  have hr_M := (ComputableInPolyTime.snd E encNat).comp hEM1
  have hmask_M := ComputableInPolyTime.snd ER encBits
  have hs1_M := computableInPolyTime_powMod hN_M (computableInPolyTime_unitOrOne hN_M hr_M)
    (.const 2)
  have hstream := computableInPolyTime_bgStream hN_M hmask_M hs1_M hm_M
  exact (isPPTOn_sampleModNat hwidth hN).bind_with
    ((ComputableInPolyTime.sampleList (hlenN.comp hER1)).bind_with
      (hmask_M.prod hstream).encoding_comp.isPPTOn)

/-- `decrypt` is computable in polynomial time. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) encBits := by
  unfold decrypt decryptNat blumOrder blumSqrtExp
  have hsk := ComputableInPolyTime.fst encBits encBits
  have hct := ComputableInPolyTime.snd encBits encBits
  have hp := ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.undelimit.comp' hsk)
  have hq := ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.dropDelimited.comp' hsk)
  have hmask := ComputableInPolyTime.undelimit.comp' hct
  have hrest := ComputableInPolyTime.dropDelimited.comp' hct
  have hfin := ComputableInPolyTime.bitsToNat.comp' (ComputableInPolyTime.undelimit.comp' hrest)
  have hbits := ComputableInPolyTime.dropDelimited.comp' hrest
  have hN := ComputableInPolyTime.binary_mul' hp hq
  have ht := ComputableInPolyTime.binary_div'
    (.binary_mul' (.binary_sub' hp (.const 1)) (.binary_sub' hq (.const 1))) (.const 4)
  have hu := ComputableInPolyTime.binary_div' (.binary_add' ht (.const 1)) (.const 2)
  have hlen : ComputableInPolyTime (fun x : List Bool × List Bool =>
      (dropDelimited (dropDelimited x.2)).length) (encProd encBits encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hbits)
  have hv := computableInPolyTime_powMod ht hu hlen
  have hs1 := computableInPolyTime_powMod hN hfin hv
  exact (ComputableInPolyTime.snd encNat encBits).comp
    (computableInPolyTime_bgStream hN hmask hs1 hbits)

/-! ### Perfect correctness -/

/-- Key pairs in the support of `keyGen gen n` come from a valid `BlumDesc`. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp BlumDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ d : BlumDesc, keys = (encNat d.modulus, encProd encNat encNat (d.p, d.q)) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys
  obtain ⟨d, _, rfl⟩ := hkeys
  exact ⟨d, rfl⟩

/-- Ciphertexts in the support of `encrypt n (encNat N) m` arise from a unit seed `s₀` and a
mask word `mask`. -/
theorem exists_of_mem_support_encrypt {n N : ℕ} {m ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encNat N) m)).support) :
    ∃ (r : ℕ) (mask : List Bool), r.Coprime N ∧
      let res := bgStream N mask (powMod N r 2) m
      ct = encProd encBits (encProd encNat encBits) (mask, res.1, res.2) := by
  simp only [encrypt, ofBits_encNat, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hct
  obtain ⟨r, _, mask, _, rfl⟩ := hct
  exact ⟨unitOrOne N r, mask, coprime_unitOrOne N r, rfl⟩

/-- **Perfect correctness of word-level Blum–Goldwasser encryption**: for every key pair in the
support of `keyGen gen n`, every bit-word message `m`, and every ciphertext `ct` in the support
of `encrypt n pk m`, decryption recovers `m`. -/
theorem decrypt_encrypt {gen : ℕ → ProbComp BlumDesc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) (m : List Bool)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = m := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk] at hct ⊢
  obtain ⟨r, mask, hr, hct_eq⟩ := exists_of_mem_support_encrypt hct
  have hblum : IsBlumModulus d.p d.q := ⟨⟨d.hp, d.hp3⟩, ⟨d.hq, d.hq3⟩, d.hpq⟩
  have hN0 : d.modulus ≠ 0 := d.modulus_pos.ne'
  have : NeZero (d.p * d.q) := ⟨hN0⟩
  let s₀ : (ZMod (d.p * d.q))ˣ := ZMod.unitOfCoprime r hr
  have hpow : powMod d.modulus r 2 = powMod (d.p * d.q) (s₀ : ZMod (d.p * d.q)).val 2 := by
    rw [powMod_of_ne_zero hN0, powMod_of_ne_zero hN0, ZMod.coe_unitOfCoprime, ZMod.val_natCast,
      Nat.pow_mod]
  rw [hct_eq]
  dsimp only [decrypt]
  rw [undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat,
    undelimit_encProd, dropDelimited_encProd, undelimit_encProd, dropDelimited_encProd,
    ofBits_encNat, encBits_apply, hpow]
  exact decryptNat_bgStream hblum mask s₀ m

end Cslib.Crypto.BlumGoldwasser
