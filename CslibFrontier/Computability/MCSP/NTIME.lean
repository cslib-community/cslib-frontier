/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# MCSP in nondeterministic quasi-linear time

`MCSP.mem_NP` puts MCSP in `NP` with a polynomial verifier. This module proves a near-linear
nondeterministic time bound. For a threshold `s₁` computable in polynomial time from `m` in unary
to unary (for example `fun m => m ^ k`, by `ComputableInPolyTime.unary_pow`), the truth tables of
length `N = 2 ^ m` with a circuit of at most `s₁ m` gates (`Cslib.GapMCSP.yesSet s₁`, the
yes-instances of Gap-MCSP and the language of `MCSP[s₁]`) form a language in
`NTIME (N * (log N + 1) ^ K)` for some exponent `K` that depends on `s₁`
(`Cslib.GapMCSP.exists_yesSet_mem_NTIME_polylog`). The result is original: the argument is the
standard guess-and-verify one, carried out on the library's multi-tape machines with their costs.

**The verifier.** The certificate is a circuit in the format of
`Cslib.Circuits.Boolean.readCertificate`, of length `certLength m (s₁ m)`. The verifier streams the
table once (`Turing.MultiTapeTM.ComputableInTimeAndSpace.foldl_bits_pair_stream_sum`). Its state
holds `m`, `s₁ m`, the certificate, the index `i` of the next table bit and the verdict so far, and
each round compares the circuit at the point numbered `i` with the table bit. At the end it checks
that the table has `2 ^ m` bits and that the certificate is a well-formed circuit.

**Why streaming.** A verifier that looks table bits up, such as `Cslib.MCSP.tableVerifier`, pays
the length of the table for every lookup on a Turing machine, so the natural bound for it is
quadratic in `N`. The stream never copies the table, so the run costs the sum of its rounds. The
state is polylogarithmic in `N` and a round is polynomial in the state, so the run costs
`N * polylog N`.

## Main results

* `Cslib.GapMCSP.exists_yesSet_mem_NTIME_polylog`: `GapMCSP.yesSet s₁ ∈ NTIME` of
  `fun n => (n + 1) * (Nat.log 2 n + 1) ^ K` for some `K`, when `s₁` is polynomial-time in unary.
-/

public section

namespace Cslib.GapMCSP

open Turing Turing.MultiTapeTM Cslib.Complexity Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean

/-- **Streaming with a polynomial-time step.** If a step on a state and one bit is polynomial-time,
and `D p` bounds every state reached while streaming `p.2` from `p.1`, the stream runs within time
`(|p.2| + 1) (D p + 1)^d` for a fixed `d`: the input is never copied, so a round costs a power of
the state only. -/
private theorem stream_inO {σ : Type} {enc : σ ↪ List Bool} {step : σ → Bool → σ}
    (hstep : ComputableInPolyTime (fun p : σ × Bool => step p.1 p.2) (encProd enc encBool) enc)
    (D : σ × List Bool → ℕ)
    (hD : ∀ p : σ × List Bool, ∀ i ≤ p.2.length,
      (enc ((p.2.take i).foldl step p.1)).length ≤ D p) :
    ∃ d, ComputableInO (fun p : σ × List Bool => p.2.foldl step p.1) (encProd enc encBits) enc
      (fun p => (p.2.length + 1) * (D p + 1) ^ d) (fun p => (D p + 1) ^ d) := by
  obtain ⟨d, e, ⟨⟨t, s, ⟨ct, ht⟩, ⟨cs, hs⟩, hf⟩, -⟩⟩ := hstep.exists_degree
  have hin : ∀ p : σ × List Bool, ∀ i (hi : i < p.2.length),
      (encProd enc encBool ((p.2.take i).foldl step p.1, p.2[i])).length + 1 ≤ 3 * (D p + 1) := by
    intro p i hi
    have := hD p i hi.le
    simp only [length_encProd, encBool_apply, List.length_singleton]
    omega
  obtain ⟨c, hc⟩ := hf.foldl_bits_pair_stream_sum
    (R := fun p _ => ct * (3 * (D p + 1)) ^ d + 2 * D p + 1)
    (Q := fun p => cs * (3 * (D p + 1)) ^ d) (B := D)
    (fun p i hi => by
      have h1 : t ((p.2.take i).foldl step p.1, p.2[i]) ≤
          ct * ((encProd enc encBool ((p.2.take i).foldl step p.1, p.2[i])).length + 1) ^ d :=
        ht _
      have h2 : ct * ((encProd enc encBool ((p.2.take i).foldl step p.1, p.2[i])).length + 1) ^ d
          ≤ ct * (3 * (D p + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hin p i hi) d)
      have h3 := hD p i hi.le
      have h4 := hD p (i + 1) hi
      omega)
    (fun p i hi => (hs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hin p i hi) d)))
    (fun p i hi => hD p i hi)
  set k := c * ((ct + cs + 2) * 3 ^ (d + 1)) + 1 with hk
  have hbig : ∀ p : σ × List Bool, 3 * (D p + 1) ≤ (3 * (D p + 1)) ^ (d + 1) ∧
      (3 * (D p + 1)) ^ d ≤ (3 * (D p + 1)) ^ (d + 1) ∧
      (3 * (D p + 1)) ^ (d + 1) = 3 ^ (d + 1) * (D p + 1) ^ (d + 1) := fun p =>
    ⟨Nat.le_self_pow (by omega) _, Nat.pow_le_pow_right (by omega) (by omega), mul_pow _ _ _⟩
  refine ⟨d + 1, ComputableInO.of_bounds hc k (fun p => ?_) (fun p => ?_) (fun p => ?_)⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    obtain ⟨hZ, hZ', hZe⟩ := hbig p
    set Z := (3 * (D p + 1)) ^ (d + 1)
    set L := p.2.length
    have hW : (ct + cs + 2) * Z = ct * Z + cs * Z + 2 * Z := by ring
    have h1 := Nat.mul_le_mul_left ct hZ'
    have hR : ct * (3 * (D p + 1)) ^ d + 2 * D p + 1 ≤ (ct + cs + 2) * Z := by omega
    have hL := Nat.mul_le_mul_left L hR
    calc c * (L * (ct * (3 * (D p + 1)) ^ d + 2 * D p + 1) + D p + 1)
        ≤ c * (L * ((ct + cs + 2) * Z) + (ct + cs + 2) * Z) := by
          apply Nat.mul_le_mul_left
          omega
      _ = c * ((ct + cs + 2) * 3 ^ (d + 1)) * ((L + 1) * (D p + 1) ^ (d + 1)) := by
          rw [hZe]; ring
      _ ≤ k * ((L + 1) * (D p + 1) ^ (d + 1) + 1) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · obtain ⟨hZ, hZ', hZe⟩ := hbig p
    set Z := (3 * (D p + 1)) ^ (d + 1)
    have hW : (ct + cs + 2) * Z = ct * Z + cs * Z + 2 * Z := by ring
    have h1 := Nat.mul_le_mul_left cs hZ'
    calc c * (cs * (3 * (D p + 1)) ^ d + D p + 1)
        ≤ c * ((ct + cs + 2) * Z) := by
          apply Nat.mul_le_mul_left
          omega
      _ = c * ((ct + cs + 2) * 3 ^ (d + 1)) * (D p + 1) ^ (d + 1) := by rw [hZe]; ring
      _ ≤ k * ((D p + 1) ^ (d + 1) + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · have h := hD p p.2.length le_rfl
    rw [List.take_length] at h
    have hX : D p + 1 ≤ (D p + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
    have h1 : 1 ≤ k := by omega
    calc (enc (p.2.foldl step p.1)).length ≤ 1 * ((D p + 1) ^ (d + 1) + 1) := by omega
      _ ≤ k * ((D p + 1) ^ (d + 1) + 1) := Nat.mul_le_mul_right _ h1

/-! ### The streaming verifier -/

namespace NTime

/-- The state of the streaming verifier. -/
private structure State where
  /-- The number of inputs `m` of the certified circuit. -/
  arity : ℕ
  /-- The gate budget `s₁ m` of the certificate. -/
  budget : ℕ
  /-- The certificate, in the format of `readCertificate`. -/
  certificate : List Bool
  /-- The index of the next truth table bit. -/
  next : ℕ
  /-- Whether the circuit agreed with every table bit read so far. -/
  agrees : Bool

/-- The state as the tuple of its fields: the arity and the budget in unary, the certificate in
bits, the index in binary and the verdict. -/
private enc_structure encState : State where
  arity : encUnary, budget : encUnary, certificate : encBits, next : encNat, agrees : encBool

/-- The value of the certified circuit at the point numbered `i` (`BitString.lowBits m i`, the
order of truth tables). -/
private def evalAt (st : State) (i : ℕ) : Bool :=
  evalCertificate st.arity st.budget st.certificate (BitString.lowBits st.arity i)

/-- **One round of the stream**: compare the circuit at the current point with the table bit `b`,
and move to the next point. -/
private def step (st : State) (b : Bool) : State :=
  { st with next := st.next + 1, agrees := st.agrees && (evalAt st st.next == b) }

/-- The initial state, from the length `n` of the table and the certificate `w`: the number of
inputs is `log₂ n` and the budget is `s₁` of it. -/
private def init (s₁ : ℕ → ℕ) (n : ℕ) (w : List Bool) : State :=
  ⟨Nat.log 2 n, s₁ (Nat.log 2 n), w, 0, true⟩

/-- Stream the table from a state. -/
private def run (q : State × List Bool) : State := q.2.foldl step q.1

/-- The verdict: every bit agreed, the table has exactly `2 ^ m` bits, and the certificate is a
well-formed circuit with at most `s₁ m` gates. -/
private def final (st : State) : Bool :=
  st.agrees && st.next == 2 ^ st.arity && validCertificate st.arity st.budget st.certificate

/-- **The verifier** for `GapMCSP.yesSet s₁`, on a truth table and a certificate. -/
private def streamVerifier (s₁ : ℕ → ℕ) (p : List Bool × List Bool) : Bool :=
  final (run (init s₁ p.1.length p.2, p.1))

/-- The certificate length: `certLength` for `m = log₂ |x|` inputs and `s₁ m` gates. -/
private def certLen (s₁ : ℕ → ℕ) (x : List Bool) : ℕ :=
  certLength (Nat.log 2 x.length) (s₁ (Nat.log 2 x.length))

/-- **The stream**, in closed form: the index advances by the length of the list, and the verdict
is the conjunction of the comparisons at the points `i, i + 1, …`. -/
private theorem foldl_step (st : State) (l : List Bool) :
    l.foldl step st =
      { st with
        next := st.next + l.length
        agrees := st.agrees && (l.zipIdx st.next).all fun t => evalAt st t.2 == t.1 } := by
  induction l generalizing st with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    simp only [step, evalAt, List.zipIdx_cons, List.all_cons, List.length_cons, Bool.and_assoc]
    congr 1
    omega

private theorem streamVerifier_eq (s₁ : ℕ → ℕ) (x w : List Bool) :
    streamVerifier s₁ (x, w) =
      ((x.zipIdx.all fun t => evalAt (init s₁ x.length w) t.2 == t.1) &&
        (x.length == 2 ^ Nat.log 2 x.length) &&
        validCertificate (Nat.log 2 x.length) (s₁ (Nat.log 2 x.length)) w) := by
  simp only [streamVerifier, run, init, foldl_step, final, Nat.zero_add, Bool.true_and]

/-- **The verifier is correct**: a truth table is in `GapMCSP.yesSet s₁` exactly when some
certificate of length `certLen s₁ x` is accepted. -/
private theorem mem_yesSet_iff (s₁ : ℕ → ℕ) (x : List Bool) :
    x ∈ yesSet s₁ ↔ ∃ w : List Bool, w.length = certLen s₁ x ∧ streamVerifier s₁ (x, w) = true := by
  change (∃ n, ∃ h : x.length = 2 ^ n,
      complexity interpretation
        (single ((truthTable n).symm fun i => x[(i : ℕ)]'(i.isLt.trans_eq h.symm))) ≤ s₁ n) ↔ _
  constructor
  · rintro ⟨n, hn, hf⟩
    have hm : Nat.log 2 x.length = n := by rw [hn, Nat.log_pow Nat.one_lt_two]
    obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity (I := interpretation)
      (f := single ((truthTable n).symm fun i : Fin (2 ^ n) =>
        x[(i : ℕ)]'(i.isLt.trans_eq hn.symm)))
    obtain ⟨w, hwlen, hvalid, heval⟩ := exists_validCertificate_of_circuit c (hsize ▸ hf)
    refine ⟨w, by rw [certLen, hm, hwlen], ?_⟩
    rw [streamVerifier_eq, hm]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hvalid, and_true]
    refine ⟨fun t ht => ?_, hn⟩
    obtain ⟨b, i⟩ := t
    have hget := List.mem_zipIdx_iff_getElem?.1 ht
    simp only at hget
    have hi : i < x.length := by
      by_contra hc'
      rw [List.getElem?_eq_none (by omega)] at hget
      simp at hget
    have hb : x[i] = b := by
      rw [List.getElem?_eq_getElem hi] at hget
      exact Option.some.inj hget
    set k : Fin (2 ^ n) := ⟨i, hn ▸ hi⟩
    have hk := BitString.lowBits_eq_ofFn_equivFin_symm n k
    simp only [evalAt, init, hm]
    rw [show i = (k : ℕ) from rfl, hk, heval, Circuit.computes_single_iff.1 hc]
    simp [k, hb]
  · rintro ⟨w, -, hV⟩
    rw [streamVerifier_eq] at hV
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
    obtain ⟨⟨hall, hlen⟩, hvalid⟩ := hV
    set m := Nat.log 2 x.length
    refine ⟨m, hlen, ?_⟩
    obtain ⟨C, hCS, hCeval⟩ := exists_circuit_of_validCertificate hvalid
    refine complexity_le_iff.2 ⟨C, Circuit.computes_single_iff.2 fun y => ?_, hCS⟩
    set k := BitString.equivFin m y
    have hk := BitString.lowBits_eq_ofFn_equivFin_symm m k
    rw [Equiv.symm_apply_apply] at hk
    have hki : (k : ℕ) < x.length := by have := k.isLt; omega
    have hmem : (x[(k : ℕ)], (k : ℕ)) ∈ x.zipIdx :=
      List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_eq_getElem hki])
    have h := hall _ hmem
    simp only [evalAt, init] at h
    rw [hCeval, ← hk, h]
    simp [k]

/-! ### The machines -/

/-- A polynomial-time function is computable within a fixed power of its input length. -/
private theorem inO_of_polyTime {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : ComputableInPolyTime f encIn encOut) :
    ∃ d, ComputableInO f encIn encOut (fun a => ((encIn a).length + 1) ^ d)
      (fun a => ((encIn a).length + 1) ^ d) :=
  let ⟨d, _, h⟩ := h.exists_degree
  ⟨d, h.inO⟩

/-- The round of the stream is polynomial-time. -/
private theorem polyTime_step :
    ComputableInPolyTime (fun p : State × Bool => step p.1 p.2) (encProd encState encBool)
      encState := by
  unfold step evalAt
  fun_prop

/-- The verdict is polynomial-time. -/
private theorem polyTime_final : ComputableInPolyTime final encState encBool := by
  unfold final
  fun_prop

variable {s₁ : ℕ → ℕ}

/-- The initial state from the length of the table (in binary) and the certificate. -/
private theorem polyTime_init (hs₁ : ComputableInPolyTime s₁ encUnary encUnary) :
    ComputableInPolyTime (fun q : ℕ × List Bool => init s₁ q.1 q.2) (encProd encNat encBits)
      encState := by
  unfold init
  fun_prop

/-- The certificate length from the length of the table (in binary). -/
private theorem polyTime_certLength (hs₁ : ComputableInPolyTime s₁ encUnary encUnary) :
    ComputableInPolyTime (fun n : ℕ => certLength (Nat.log 2 n) (s₁ (Nat.log 2 n))) encNat
      encUnary := by
  have hlog := ComputableInPolyTime.binary_log_two
  have hs := hs₁.comp hlog
  unfold certLength
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hs
    (ComputableInPolyTime.unary_add' hlog hs)) (ComputableInPolyTime.unary_mul' hs
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.unary_add' hlog hs))))

/-- The bound on the states of the stream of the verifier. -/
private def stateBound (q : State × List Bool) : ℕ :=
  2 * q.1.arity + 2 * q.1.budget + 2 * q.1.certificate.length +
    2 * Nat.size (q.1.next + q.2.length) + 5

/-- **The stream of the verifier**, within `|x| · stateBound^d` steps. -/
private theorem run_inO : ∃ d, ComputableInO run (encProd encState encBits) encState
    (fun q => (q.2.length + 1) * (stateBound q + 1) ^ d) (fun q => (stateBound q + 1) ^ d) := by
  obtain ⟨d, h⟩ := stream_inO polyTime_step stateBound (fun q i hi => by
    rw [foldl_step]
    simp only [stateBound, encState_apply, length_encProd, encNat_apply, Nat.size_eq_bits_len,
      encBool_apply, List.length_singleton, encUnary_apply, List.length_replicate,
      encBits_apply]
    have := Nat.size_le_size (show q.1.next + (q.2.take i).length ≤ q.1.next + q.2.length by
      simp only [List.length_take]; omega)
    omega)
  exact ⟨d, h⟩

/-! ### The polylogarithmic bound -/

/-- A bound on every short word the verifier handles on a table of length `N`. -/
private def phi (s₁ : ℕ → ℕ) (N : ℕ) : ℕ :=
  4 * Nat.log 2 N + 4 * s₁ (Nat.log 2 N) + 2 * certLength (Nat.log 2 N) (s₁ (Nat.log 2 N)) +
    2 * Nat.size N + 8

/-- **`phi` is polylogarithmic**: a polynomial-time threshold is polynomial in `m = log₂ N`. -/
private theorem phi_le (hs₁ : ComputableInPolyTime s₁ encUnary encUnary) :
    ∃ c e, ∀ N, phi s₁ N ≤ c * (Nat.size N + 1) ^ e := by
  obtain ⟨cs, es, hcs⟩ : ∃ c e, ∀ m, s₁ m ≤ c * (m + 1) ^ e := by
    obtain ⟨d, e, h⟩ := hs₁.exists_degree
    obtain ⟨c, hc⟩ := h.2
    exact ⟨c, e, fun m => by simpa using hc m⟩
  have hlog : DegreeBounded (fun N => Nat.size N) (fun N => Nat.log 2 N) 1 :=
    DegreeBounded.self.mono fun N => by
      simpa only [Nat.log2_eq_log_two] using Nat.log2_le_size N
  have hS : DegreeBounded (fun N => Nat.size N) (fun N => s₁ (Nat.log 2 N)) (1 * es) :=
    DegreeBounded.comp (size' := id) (g := fun N => Nat.log 2 N) ⟨cs, hcs⟩ hlog
  have hsum := (hlog.add_max hS).add_const 1
  have hcert : DegreeBounded (fun N => Nat.size N)
      (fun N => certLength (Nat.log 2 N) (s₁ (Nat.log 2 N))) _ :=
    ((hsum.mul hsum).smul 3).mono fun N => by
      have := certLength_le_three_mul_sq (Nat.log 2 N) (s₁ (Nat.log 2 N))
      rw [sq] at this
      exact this
  have hphi : DegreeBounded (fun N => Nat.size N) (phi s₁) _ :=
    ((((hlog.smul 4).add_max (hS.smul 4)).add_max (hcert.smul 2)).add_max
      (DegreeBounded.self.smul 2)).add_const 8
  obtain ⟨c, hc⟩ := hphi
  exact ⟨c, _, hc⟩

end NTime

open NTime in
/-- **`MCSP[s₁]` is in nondeterministic quasi-linear time.** For a threshold `s₁` computable in
polynomial time from `m` in unary to unary, such as `fun m => m ^ k`
(`ComputableInPolyTime.unary_pow`), the truth tables of length `N = 2 ^ m` with a circuit of at
most `s₁ m` gates form a language in `NTIME (N * (log N + 1) ^ K)` for some `K`, on the library's
multi-tape machines with `encBits`. The exponent `K` depends on `s₁`. This is the language of
`MCSP[s₁]` and the yes-instances of `GapMCSP[s₁, s₂]`. -/
theorem exists_yesSet_mem_NTIME_polylog {s₁ : ℕ → ℕ}
    (hs₁ : ComputableInPolyTime s₁ encUnary encUnary) :
    ∃ K, (yesSet s₁ : Set (List Bool)) ∈
      NTIME encBits fun n => (n + 1) * (Nat.log 2 n + 1) ^ K := by
  obtain ⟨K, hK⟩ : ∃ K, (yesSet s₁ : Set (List Bool)) ∈
      NTIME encBits fun n => (n + 1) * (Nat.size n + 1) ^ K := by
    obtain ⟨dG, hG⟩ := inO_of_polyTime (polyTime_certLength hs₁)
    obtain ⟨dI, hI⟩ := inO_of_polyTime (polyTime_init hs₁)
    obtain ⟨dR, hR⟩ := run_inO
    obtain ⟨dF, hF⟩ := inO_of_polyTime polyTime_final
    obtain ⟨c, e, hc⟩ := phi_le hs₁
    have hlen := ComputableInO.lengthNat
    have hfst := ComputableInO.fst encBits encBits
    have hsnd := ComputableInO.snd encBits encBits
    have hℓ := hG.comp hlen
    have hV := hF.comp (hR.comp ((hI.comp ((hlen.comp hfst).prod hsnd)).prod hfst))
    have hset : (yesSet s₁ : Set (List Bool)) =
        {x | ∃ w : List Bool, w.length = certLen s₁ x ∧ streamVerifier s₁ (x, w) = true} :=
      Set.ext fun x => mem_yesSet_iff s₁ x
    rw [hset]
    refine ⟨e * (dG + dI + dR + dF + 1), ?_⟩
    refine setOf_exists_mem_NTIME (V := streamVerifier s₁) (ℓ := certLen s₁) hℓ hV
      (C := 100 * (c ^ (dG + dI + dR + dF + 1) + 1)) fun a w hw => ?_
    simp only [Function.comp_apply, length_encProd, encBits_apply]
    have hrun : (encState (run (init s₁ a.length w, a))).length =
        stateBound (init s₁ a.length w, a) := by
      simp only [run, foldl_step, stateBound, init, encState_apply, length_encProd,
        encUnary_apply, List.length_replicate, encNat_apply, Nat.size_eq_bits_len, encBool_apply,
        List.length_singleton, encBits_apply]
      omega
    rw [hrun]
    simp only [stateBound, init, Nat.zero_add, encNat_apply, Nat.size_eq_bits_len, hw, certLen]
    set N := a.length
    set m := Nat.log 2 N
    set S := s₁ m
    set L := certLength m S
    set E := dG + dI + dR + dF + 1 with hE
    have hX : phi s₁ N = 4 * m + 4 * S + 2 * L + 2 * Nat.size N + 8 := rfl
    set Y := phi s₁ N ^ E with hYdef
    have hX1 : 1 ≤ phi s₁ N := by rw [hX]; omega
    have hpow : ∀ d, d ≤ E → ∀ u, u ≤ phi s₁ N → u ^ d ≤ Y := fun d hd u hu =>
      (Nat.pow_le_pow_left hu d).trans (Nat.pow_le_pow_right hX1 hd)
    have h2 := hpow dG (by omega) (Nat.size N + 1) (by rw [hX]; omega)
    have h3 := hpow dI (by omega) (2 * Nat.size N + 1 + L + 1) (by rw [hX]; omega)
    have h4 := hpow dR (by omega) (2 * m + 2 * S + 2 * L + 2 * Nat.size N + 5 + 1)
      (by rw [hX]; omega)
    have h5 := hpow dF (by omega) (2 * m + 2 * S + 2 * L + 2 * Nat.size N + 5 + 1)
      (by rw [hX]; omega)
    have hL : L ≤ Y :=
      (show L ≤ phi s₁ N by rw [hX]; omega).trans (Nat.le_self_pow (by omega) _)
    have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ hX1
    have hY : Y ≤ c ^ E * (Nat.size N + 1) ^ (e * E) :=
      calc Y ≤ (c * (Nat.size N + 1) ^ e) ^ E := Nat.pow_le_pow_left (hc N) E
        _ = c ^ E * (Nat.size N + 1) ^ (e * E) := by rw [mul_pow, ← pow_mul]
    have e4 := Nat.mul_le_mul_left (N + 1) h4
    have hP1 : N + 1 ≤ (N + 1) * Y := Nat.le_mul_of_pos_right _ hY1
    have hP2 : Y ≤ (N + 1) * Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hP3 := Nat.mul_le_mul_left (N + 1) hY
    set Z := (Nat.size N + 1) ^ (e * E)
    have hZ : (N + 1) * (c ^ E * Z) ≤ (c ^ E + 1) * ((N + 1) * Z) := by nlinarith
    nlinarith [e4, hP1, hP2, hP3, hZ, h2, h3, h5, hL]
  have hsz : ∀ n, Nat.size n + 1 ≤ 2 * (Nat.log 2 n + 1) := fun n => by
    have := Nat.size_le_log_two_add_one n
    omega
  refine ⟨K, NTIME_mono_of_le_mul_add (C := 2 ^ K) (fun n => ?_) hK⟩
  calc (n + 1) * (Nat.size n + 1) ^ K ≤ (n + 1) * (2 * (Nat.log 2 n + 1)) ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hsz n) K)
    _ = 2 ^ K * ((n + 1) * (Nat.log 2 n + 1) ^ K) := by rw [mul_pow]; ring
    _ ≤ 2 ^ K * ((n + 1) * (Nat.log 2 n + 1) ^ K) + 2 ^ K := Nat.le_add_right _ _

end Cslib.GapMCSP
