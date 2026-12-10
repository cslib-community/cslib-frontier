/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.ValueQuery
public import CslibFrontier.Crypto.Computational.MLDSA.QuantumSigning
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Probability.PMF.Uniform

/-!
# Programming ML-DSA challenge-expansion rows and digest-indexed sparse challenges

* **Programming the raw challenge-expansion row**: This implementation chooses the 221-byte minimum
  permitted by [FIPS 204][NISTFIPS204], Appendix C, Table 3, for bounded Algorithm 29. The
  insertion positions on a successful bounded row encode an ordered support. Transporting their
  final positions backward through the swaps changes only accepted candidate bytes. Sorting the
  source and target supports gives an invertible relabeling. The used sign bits are set from the
  target at each label's destination. Rejected candidates, the unconsumed suffix and unused sign
  bits retain their exact values. The row exchange and its distribution theorem are original.
  `uniform_exchangeSampleInBall` gives the joint law of the entire raw row and the optional
  challenge, including exhaustion.
* **Sparse challenges at the digest inputs**: [FIPS 204][NISTFIPS204], Algorithm 29 reads a
  SHAKE256 prefix at the digest in the signature. Exchange these 221-byte rows with independent
  signed sparse polynomials simultaneously at every digest. The whole pair of raw oracles has its
  original distribution, so the exchange applies before key generation and also to coherent
  queries, including longer reads at the same addresses. The sparse table here is indexed by
  digest. In [Dilithium v3.1][BaiEtAl2021Dilithium], §6.1, SelfTargetMSIS indexes challenges by the
  full lattice product and message.
-/

public section

/-! ## Programming the raw challenge-expansion row of ML-DSA -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

namespace ChallengeRow

private def Trace.raw {i n : ℕ} : Trace i n → List Byte
  | .done tail => tail
  | .reject b _ t | .accept b _ t => b :: t.raw

private theorem Trace.parse_raw {i n : ℕ} (t : Trace i n) : parse i n t.raw = some t := by
  induction t with
  | done => rw [Trace.raw, parse_zero]
  | reject b h t ih => simp [Trace.raw, parse_cons, h, ih]
  | accept b h t ih => simp [Trace.raw, parse_cons, Nat.not_lt_of_ge h, ih]

private theorem raw_of_parse {i n : ℕ} {xs : List Byte} {t : Trace i n}
    (h : parse i n xs = some t) : t.raw = xs := by
  induction xs generalizing i n t with
  | nil =>
    cases n with
    | zero =>
      rw [parse_zero] at h
      cases Option.some.inj h
      rfl
    | succ k =>
      rw [parse_nil] at h
      cases h
  | cons b rest ih =>
    cases n with
    | zero =>
      rw [parse_zero] at h
      cases Option.some.inj h
      rfl
    | succ k =>
      rw [parse_cons] at h
      split_ifs at h with hb <;>
        (obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
         exact congrArg (b :: ·) (ih hu))

@[ext] private structure FixedAbove (i : ℕ) where
  e : Equiv.Perm Byte
  fixes : ∀ j : Byte, i ≤ j.val → e j = j

private def FixedAbove.symm {i : ℕ} (p : FixedAbove i) : FixedAbove i :=
  ⟨p.e.symm, fun j hj => p.e.symm_apply_eq.mpr (p.fixes j hj).symm⟩

private theorem FixedAbove.below {i : ℕ} (p : FixedAbove (i + 1)) (b : Byte) (hb : b.val ≤ i) :
    (p.e b).val ≤ i := by
  by_contra h
  rw [← p.e.injective (p.fixes (p.e b) (by lia))] at hb
  exact h hb

-- Before the insertion, conjugating by its old and new swaps leaves the current index fixed.
private def FixedAbove.step {i : ℕ} (p : FixedAbove (i + 1)) (b : Byte) (hb : b.val ≤ i)
    (hi : i < 256) : FixedAbove i :=
  let k : Byte := ⟨i, hi⟩
  ⟨((Equiv.swap k b).trans p.e).trans (Equiv.swap k (p.e b)), fun j hj => by
    by_cases hjk : j = k
    · subst j
      simp
    · have hj' : i + 1 ≤ j.val := by
        have ne : j.val ≠ i := fun h => hjk (Fin.ext h)
        lia
      have hbj : j ≠ b := fun h => by subst j; lia
      have hcj : j ≠ p.e b := fun h => by have := p.below b hb; rw [← h] at this; lia
      simp [Equiv.swap_apply_of_ne_of_ne hjk hbj, p.fixes j hj',
        Equiv.swap_apply_of_ne_of_ne hjk hcj]⟩

-- Walk backward from the final support permutation. A rejected draw has no swap to undo.
private def Trace.move {i n : ℕ} (t : Trace i n) (bound : i + n ≤ 256)
    (p : FixedAbove (i + n)) : Trace i n × FixedAbove i :=
  match t with
  | .done tail => (.done tail, p)
  | .reject b h t =>
    let (u, q) := t.move bound p
    (.reject b h u, q)
  | .accept (i := i) (n := k) b h t =>
    let (u, q) := t.move (by lia) ⟨p.e, fun j hj => p.fixes j (by lia)⟩
    (.accept (q.e b) (q.below b h) u, q.step b h (by lia))

private theorem Trace.move_perm {i n : ℕ} (t : Trace i n) (h : i + n ≤ 256)
    (p : FixedAbove (i + n)) (j : Byte) :
    (t.move h p).1.perm ((t.move h p).2.e j) = p.e (t.perm j) := by
  induction t generalizing j with
  | done => rfl
  | reject b hb t ih => exact ih _ _ j
  | @accept i n b hb t ih =>
    let q : FixedAbove ((i + 1) + n) := ⟨p.e, fun k hk => p.fixes k (by lia)⟩
    let out := t.move (by lia) q
    let k : Byte := ⟨i, by lia⟩
    have hk : Fin.ofNat 256 i = k := Fin.ext (Nat.mod_eq_of_lt (by lia))
    change out.1.perm (Equiv.swap (Fin.ofNat 256 i) (out.2.e b)
      (Equiv.swap k (out.2.e b) (out.2.e (Equiv.swap k b j)))) = p.e (t.perm _)
    rw [hk, Equiv.swap_apply_self]
    exact ih _ q (Equiv.swap k b j)

private theorem Trace.move_symm {i n : ℕ} (t : Trace i n) (h : i + n ≤ 256)
    (p : FixedAbove (i + n)) :
    (t.move h p).1.move h p.symm = (t, (t.move h p).2.symm) := by
  induction t with
  | done => rfl
  | reject b hb t ih => simp only [Trace.move, ih]
  | @accept i n b hb t ih =>
    let q : FixedAbove ((i + 1) + n) := ⟨p.e, fun k hk => p.fixes k (by lia)⟩
    let out := t.move (by lia) q
    let rebuild (z : Trace (i + 1) n × FixedAbove (i + 1)) :=
      (Trace.accept (z.2.e (out.2.e b)) (z.2.below _ (out.2.below b hb)) z.1,
        z.2.step (out.2.e b) (out.2.below b hb) (by lia))
    change rebuild (out.1.move _ q.symm) = _
    refine (congrArg rebuild (ih (by lia) q : out.1.move _ q.symm = (t, out.2.symm))).trans ?_
    refine Prod.ext (by simp [rebuild, FixedAbove.symm, out])
      (FixedAbove.ext <| Equiv.ext fun j => ?_)
    simp [rebuild, Trace.move, FixedAbove.step, FixedAbove.symm, out, q]

private def Trace.pattern {i n : ℕ} : Trace i n → List (Option Byte)
  | .done tail => tail.map some
  | .reject b _ t => some b :: t.pattern
  | .accept _ _ t => none :: t.pattern

private theorem Trace.pattern_move {i n : ℕ} (t : Trace i n) (h : i + n ≤ 256)
    (p : FixedAbove (i + n)) : (t.move h p).1.pattern = t.pattern := by
  induction t with
  | done => rfl
  | reject b _ t ih => exact congrArg (some b :: ·) (ih ..)
  | accept _ _ t ih => exact congrArg (none :: ·) (ih ..)

private theorem Trace.length_pattern {i n : ℕ} (t : Trace i n) :
    t.pattern.length = t.raw.length := by
  induction t <;> simp_all [Trace.pattern, Trace.raw]

/-- A signed weight-τ challenge, as returned by the sparse challenge oracle. -/
abbrev Target (s : Level) := {c : Poly // InBall s.params.τ c}

instance (s : Level) : Nonempty (Target s) :=
  ⟨⟨_, inBall_signedTail s (List.replicate 64 false) (Equiv.refl _)⟩⟩

private def Target.support {s : Level} (c : Target s) : Finset Byte :=
  Finset.univ.filter fun i => c.val i ≠ 0

private def Target.positions {s : Level} (c : Target s) :
    Fin s.params.τ ⊕ Fin (256 - s.params.τ) ≃ Byte :=
  finSumEquivOfFinset (s := c.support) c.property.2 (by
    rw [Finset.card_compl, Fintype.card_fin]
    exact congrArg (256 - ·) c.property.2)

private theorem Target.left_positions {s : Level} (c : Target s) (i : Fin s.params.τ) :
    c.val (c.positions (.inl i)) ≠ 0 := by
  exact (Finset.mem_filter.mp (c.support.orderEmbOfFin_mem c.property.2 i)).2

private theorem Target.right_positions {s : Level} (c : Target s) (i : Fin (256 - s.params.τ)) :
    c.val (c.positions (.inr i)) = 0 := by
  have h := (c.supportᶜ.orderIsoOfFin (by
    rw [Finset.card_compl, Fintype.card_fin]
    exact congrArg (256 - ·) c.property.2) i).property
  exact not_not.mp fun hn => Finset.mem_compl.mp h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

private def Target.transfer {s : Level} (c d : Target s) : FixedAbove 256 :=
  ⟨c.positions.symm.trans d.positions, fun j h => by have := j.isLt; lia⟩

private theorem Target.transfer_nonzero {s : Level} (c d : Target s) (j : Byte) :
    d.val ((c.transfer d).e j) ≠ 0 ↔ c.val j ≠ 0 := by
  obtain ⟨x, rfl⟩ := c.positions.surjective j
  cases x with
  | inl i => simp [Target.transfer, c.left_positions, d.left_positions]
  | inr i => simp [Target.transfer, c.right_positions, d.right_positions]

private abbrev start (s : Level) := 256 - s.params.τ

private theorem span_level (s : Level) : start s + s.params.τ = 256 := by cases s <;> decide
private theorem signs_fit (s : Level) : s.params.τ ≤ 64 := by cases s <;> decide

private def label {s : Level} (j : ℕ) (hj : j < s.params.τ) : Byte :=
  ⟨start s + j, by have := span_level s; lia⟩

private theorem label_coeff {s : Level} (signs : Fin 64 → Bool) {j : ℕ} (hj : j < s.params.τ) :
    signedTail s (List.ofFn signs) (label j hj) =
      if signs ⟨j, lt_of_lt_of_le hj (signs_fit s)⟩ then -1 else 1 := by
  have hj' := lt_of_lt_of_le hj (signs_fit s)
  have get : (List.ofFn signs)[j]! = signs ⟨j, hj'⟩ := by
    rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using hj'), List.getElem_ofFn]
  simp only [signedTail, label, Nat.not_lt_of_ge (Nat.le_add_right ..), ↓reduceIte,
    Nat.add_sub_cancel_left, get]

/-- Every nonzero coefficient of a sparse challenge polynomial is either `-1` or `1`. -/
theorem Target.coeff_of_ne {s : Level} (c : Target s) (j : Byte) (h : c.val j ≠ 0) :
    (if c.val j = -1 then -1 else 1) = c.val j := by
  have b := abs_le.mp (c.property.1 j)
  have hz : (c.val j).valMinAbs ≠ 0 :=
    fun e => h (by simpa using congrArg (Int.cast (R := ZMod 8380417)) e)
  rcases (by lia : (c.val j).valMinAbs = -1 ∨ (c.val j).valMinAbs = 1) with e | e <;>
  · rw [← ZMod.coe_valMinAbs (c.val j), e]
    decide

@[ext] private structure Success (s : Level) where
  signs : Fin 64 → Bool
  trace : Trace (start s) s.params.τ

private def Success.challenge {s : Level} (x : Success s) : Target s :=
  ⟨signedTail s (List.ofFn x.signs) ∘ x.trace.perm.symm, inBall_signedTail ..⟩

private def moved {s : Level} (t : Trace (start s) s.params.τ) (c d : Target s) :=
  t.move (span_level s).le ⟨(c.transfer d).e, fun k hk =>
    (c.transfer d).fixes k (by rwa [span_level] at hk)⟩

private def Success.program {s : Level} (x : Success s) (d : Target s) : Success s :=
  let u := (moved x.trace x.challenge d).1
  ⟨fun j => if hj : j.val < s.params.τ then decide (d.val (u.perm (label j.val hj)) = -1)
    else x.signs j, u⟩

private theorem Success.challenge_program {s : Level} (x : Success s) (d : Target s) :
    (x.program d).challenge = d := by
  let u := moved x.trace x.challenge d
  apply Subtype.ext
  funext j
  obtain ⟨k, rfl⟩ := u.1.perm.surjective j
  change signedTail s (List.ofFn (x.program d).signs) (u.1.perm.symm (u.1.perm k)) = _
  rw [Equiv.symm_apply_apply]
  let k' := u.2.e.symm k
  have route : u.1.perm k = (x.challenge.transfer d).e (x.trace.perm k') := by
    simpa only [u, moved, k', Equiv.apply_symm_apply] using x.trace.move_perm (span_level s).le
      ⟨(x.challenge.transfer d).e, fun j hj =>
        (x.challenge.transfer d).fixes j (by rwa [span_level] at hj)⟩ k'
  have supp := x.challenge.transfer_nonzero d (x.trace.perm k')
  rw [← route] at supp
  simp only [Success.challenge, Function.comp_apply, Equiv.symm_apply_apply] at supp
  by_cases hk : k.val < start s
  · have hk' : k'.val < start s := by
      by_contra! h
      have eq : k = k' := by simpa [k'] using u.2.fixes k' h
      lia
    have hd0 : d.val (u.1.perm k) = 0 := by simpa [signedTail, hk'] using supp
    simp [signedTail, hk, hd0]
  · let a := k.val - start s
    have ha : a < s.params.τ := by have := span_level s; have := k.isLt; dsimp [a]; lia
    have key : label a ha = k := Fin.ext (by dsimp [label, a]; lia)
    rw [← key, label_coeff]
    have old : k' = k := u.2.e.symm_apply_eq.mpr (u.2.fixes k (by lia)).symm
    have nz : d.val (u.1.perm k) ≠ 0 := supp.mpr (by
      rw [old, ← key, label_coeff]
      split <;> decide)
    simpa [Success.program, ha, u, key] using d.coeff_of_ne (u.1.perm k) nz

private theorem Success.program_back {s : Level} (x : Success s) (d : Target s) :
    (x.program d).program x.challenge = x := by
  have tr : (moved (x.program d).trace (x.program d).challenge x.challenge).1 = x.trace := by
    rw [x.challenge_program]
    exact congrArg Prod.fst (x.trace.move_symm (span_level s).le
      ⟨(x.challenge.transfer d).e, fun k h => (x.challenge.transfer d).fixes k
        (by rwa [span_level] at h)⟩)
  generalize hy : x.program d = y at tr ⊢
  apply Success.ext ?_ tr
  funext j
  by_cases hj : j.val < s.params.τ
  · simp only [Success.program, hj, ↓reduceDIte, tr]
    simp only [Success.challenge, Function.comp_apply, Equiv.symm_apply_apply, label_coeff, Fin.eta]
    cases hb : x.signs j <;> decide
  · simp [← hy, Success.program, hj]

private def readSigns (head : List Byte) (j : Fin 64) : Bool :=
  (Keccak.bytesToBitsLE head)[j.val]!

private def signBytes (signs : Fin 64 → Bool) : List Byte :=
  ((List.ofFn signs).toChunks 8).map Keccak.bitsToByteLE

private theorem bits_signBytes (signs : Fin 64 → Bool) :
    Keccak.bytesToBitsLE (signBytes signs) = List.ofFn signs :=
  Keccak.bytesToBitsLE_toChunks (by simp)

private theorem length_signBytes (signs : Fin 64 → Bool) : (signBytes signs).length = 8 := by
  have h := congrArg List.length (bits_signBytes signs)
  rw [Keccak.length_bytesToBitsLE, List.length_ofFn] at h
  lia

private theorem ofFn_read! {α : Type} [Inhabited α] {xs : List α} {n : ℕ} (h : xs.length = n) :
    List.ofFn (fun j : Fin n => xs[j.val]!) = xs := by
  subst n
  exact (congrArg List.ofFn (funext fun j => getElem!_pos xs j.val j.isLt)).trans (List.ofFn_get _)

private theorem bits_readSigns {head : List Byte} (h : head.length = 8) :
    List.ofFn (readSigns head) = Keccak.bytesToBitsLE head :=
  ofFn_read! (by rw [Keccak.length_bytesToBitsLE, h])

private theorem signBytes_readSigns {head : List Byte} (h : head.length = 8) :
    signBytes (readSigns head) = head :=
  Keccak.bytesToBitsLE_injective ((bits_signBytes (readSigns head)).trans (bits_readSigns h))

private theorem readSigns_signBytes (signs : Fin 64 → Bool) :
    readSigns (signBytes signs) = signs := by
  apply List.ofFn_injective
  rw [bits_readSigns (length_signBytes _), bits_signBytes]

private def decode (s : Level) (xs : List Byte) : Option (Success s) :=
  (parse (start s) s.params.τ (xs.drop 8)).map fun t => ⟨readSigns (xs.take 8), t⟩

private def Success.raw {s : Level} (x : Success s) := signBytes x.signs ++ x.trace.raw

private theorem Success.decode_raw {s : Level} (x : Success s) : decode s x.raw = some x := by
  simp [decode, Success.raw, List.take_left' (length_signBytes _),
    List.drop_left' (length_signBytes _), Trace.parse_raw, readSigns_signBytes]

private theorem Success.raw_of_decode {s : Level} {xs : List Byte} (h : 8 ≤ xs.length)
    {x : Success s} (hx : decode s xs = some x) : x.raw = xs := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hx
  change signBytes (readSigns _) ++ t.raw = _
  rw [raw_of_parse ht, signBytes_readSigns (by simp [h]), List.take_append_drop]

private theorem Success.length_program {s : Level} (x : Success s) (d : Target s) :
    (x.program d).raw.length = x.raw.length := by
  simp only [Success.raw, List.length_append, length_signBytes, ← Trace.length_pattern]
  exact congrArg (8 + List.length ·) (x.trace.pattern_move ..)

private theorem sample_decode (s : Level) (xs : List Byte) (h : 8 ≤ xs.length) :
    sampleInBallBytes s xs = (decode s xs).map fun x => x.challenge.val := by
  unfold sampleInBallBytes decode
  cases parse (start s) s.params.τ (xs.drop 8) with
  | none => rfl
  | some t =>
    change some (signedTail s _ ∘ t.perm.symm) = some
      (signedTail s (List.ofFn (readSigns (xs.take 8))) ∘ t.perm.symm)
    rw [bits_readSigns (by simp [h])]

private def bytesOfList (xs : List Byte) : FixedBytes 221 := fun j => xs[j.val]!

private theorem toList_bytesOfList {xs : List Byte} (h : xs.length = 221) :
    (bytesOfList xs).toList = xs := ofFn_read! h

private def exchange (s : Level) (r : FixedBytes 221 × Target s) : FixedBytes 221 × Target s :=
  match decode s r.1.toList with
  | none => r
  | some x => (bytesOfList (x.program r.2).raw, x.challenge)

private theorem exchange_involutive (s : Level) : Function.Involutive (exchange s) := by
  intro (row, d)
  cases hd : decode s row.toList with
  | none => simp [exchange, hd]
  | some x =>
    have hr := x.raw_of_decode (by simp) hd
    have len : (x.program d).raw.length = 221 := by rw [x.length_program, hr]; simp
    simp only [exchange, hd, toList_bytesOfList len, Success.decode_raw, Success.challenge_program,
      Success.program_back, hr, Prod.mk.injEq, and_true]
    funext j
    change (List.ofFn row)[j.val]! = row j
    rw [getElem!_pos _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]

/-- Exchange a supplied signed sparse challenge with the challenge decoded from a bounded
Algorithm 29 row. On exhaustion the complete row and the supplied challenge are unchanged.
On success the inverse is the same operation with the original challenge. -/
def exchangeSampleInBall (s : Level) :
    FixedBytes 221 × Target s ≃ FixedBytes 221 × Target s :=
  (exchange_involutive s).toPerm _

/-- Two forward exchanges restore the raw bytes and the supplied challenge. -/
theorem exchangeSampleInBall_involutive (s : Level) :
    Function.Involutive (exchangeSampleInBall s) :=
  exchange_involutive s

/-- Exactly the candidate bytes untouched by Algorithm 29 programming. On a successful row,
accepted positions are holes, while rejected positions and the unused suffix retain their bytes
at their original offsets. An exhausted row has no successful pattern. -/
def retainedCandidates (s : Level) (row : FixedBytes 221) : Option (List (Option Byte)) :=
  (decode s row.toList).map fun x => x.trace.pattern

/-- On an exhausted row, programming changes no bytes and returns the still unused challenge. -/
theorem exchangeSampleInBall_of_none {s : Level} {row : FixedBytes 221}
    (h : sampleInBallBytes s row.toList = none) (d : Target s) :
    exchangeSampleInBall s (row, d) = (row, d) := by
  rw [sample_decode s _ (by simp), Option.map_eq_none_iff] at h
  simp [exchangeSampleInBall, Function.Involutive.toPerm, exchange, h]

/-- On success the programmed bytes decode to the supplied challenge, and the second output
is the challenge originally decoded from the row. -/
theorem exchangeSampleInBall_of_some {s : Level} {row : FixedBytes 221} {c : Poly}
    (h : sampleInBallBytes s row.toList = some c) (d : Target s) :
    sampleInBallBytes s (exchangeSampleInBall s (row, d)).1.toList = some d.val ∧
      (exchangeSampleInBall s (row, d)).2.val = c := by
  rw [sample_decode s _ (by simp)] at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have len : (x.program d).raw.length = 221 := by
    rw [x.length_program, x.raw_of_decode (by simp) hx]; simp
  change sampleInBallBytes s (exchange s (row, d)).1.toList = _ ∧ (exchange s (row, d)).2.val = _
  simp only [exchange, hx, toList_bytesOfList len]
  rw [sample_decode _ _ (by rw [len]; decide), Success.decode_raw]
  simp [Success.challenge_program]

/-- The permutation restricted to successful rows gives an explicit bijection from the
preimages of any signed challenge to the preimages of any other. The inverse programs the
original challenge back into the row. -/
def fiberEquiv {s : Level} (c d : Target s) :
    {r : FixedBytes 221 // sampleInBallBytes s r.toList = some c.val} ≃
    {r : FixedBytes 221 // sampleInBallBytes s r.toList = some d.val} :=
  let fiber (a : Target s) := {r : FixedBytes 221 // sampleInBallBytes s r.toList = some a.val}
  let forward (a b : Target s) (r : fiber a) :
      fiber b :=
    ⟨(exchangeSampleInBall s (r.val, b)).1, (exchangeSampleInBall_of_some r.property b).1⟩
  let back (a b : Target s) (r : fiber a) :
      forward b a (forward a b r) = r := by
    have h : (exchangeSampleInBall s (r.val, b)).2 = a :=
      Subtype.ext (exchangeSampleInBall_of_some r.property b).2
    apply Subtype.ext
    change (exchangeSampleInBall s ((exchangeSampleInBall s (r.val, b)).1, a)).1 = r.val
    exact (congrArg (fun t =>
      (exchangeSampleInBall s ((exchangeSampleInBall s (r.val, b)).1, t)).1) h.symm).trans
        (congrArg Prod.fst (exchangeSampleInBall_involutive s (r.val, b)))
  ⟨forward c d, forward d c, back c d, back d c⟩

/-- Programming preserves the unused sign bits and every rejected or unconsumed candidate byte. -/
theorem exchangeSampleInBall_retains (s : Level) (row : FixedBytes 221) (d : Target s) :
    let new := (exchangeSampleInBall s (row, d)).1
    (Keccak.bytesToBitsLE (new.toList.take 8)).drop s.params.τ =
        (Keccak.bytesToBitsLE (row.toList.take 8)).drop s.params.τ ∧
      retainedCandidates s new = retainedCandidates s row := by
  cases hx : decode s row.toList with
  | none => simp [exchangeSampleInBall, Function.Involutive.toPerm, exchange, hx]
  | some x =>
    have hr := x.raw_of_decode (by simp) hx
    have len : (x.program d).raw.length = 221 := by rw [x.length_program, hr]; simp
    simp only [exchangeSampleInBall, Function.Involutive.toPerm, Equiv.coe_fn_mk, exchange, hx,
      toList_bytesOfList len, retainedCandidates, Success.decode_raw, Option.map_some,
      Option.some.injEq]
    refine ⟨?_, x.trace.pattern_move ..⟩
    rw [← hr]
    simp only [Success.raw, List.take_left' (length_signBytes _), bits_signBytes]
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]) fun j _ _ => ?_
    simp only [List.getElem_drop, List.getElem_ofFn]
    exact dite_eq_right (by lia)

/-- Joint law of the complete 221-byte raw row and its Algorithm 29 result. Start with uniform
bytes and an independent uniform signed weight-τ challenge. Program the row and report the
supplied challenge on success, or the original exhaustion. This has exactly the law of reading
Algorithm 29 on a single uniform byte row. -/
theorem uniform_exchangeSampleInBall (s : Level) :
    (Probability.PMF.uniformOfFintype (FixedBytes 221 × Target s)).map (fun (row, d) =>
      ((exchangeSampleInBall s (row, d)).1, (sampleInBallBytes s row.toList).map fun _ => d.val)) =
    (Probability.PMF.uniformOfFintype (FixedBytes 221)).map (fun row =>
      (row, sampleInBallBytes s row.toList)) := by
  apply Probability.PMF.uniformOfFintype_map_exchange_option
    (exchangeSampleInBall s) (fun row => sampleInBallBytes s row.toList) Subtype.val
  · exact fun h d => by rw [exchangeSampleInBall_of_none h d]; exact h
  · exact fun h d => (exchangeSampleInBall_of_some h d).1

end ChallengeRow

end Cslib.Crypto.MLDSA.FIPS204

end

/-! ## Sparse challenges at the digest inputs of the ML-DSA random oracle -/

section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability Cslib.Quantum

private abbrev DigestWord (s : Level) := BitString (8 * digestBytes s)

/-- Install the sparse oracle's signed challenges in the 221-byte expansion prefixes at digest
addresses. Exhausted rows retain their bytes. All uses of each raw address see one stream. -/
@[expose] def Xofs.withSparseDigestChallenges (H : Xofs) (s : Level)
    (rows : BitString (8 * digestBytes s) → FixedBytes 221)
    (challenges : BitString (8 * digestBytes s) → ChallengeRow.Target s) : Xofs :=
  H.withPrefixLists (8 * digestBytes s) fun x =>
    let digest := (Vector.ofFn x).get
    let row : FixedBytes 221 := (Vector.ofFn (rows digest)).get
    (ChallengeRow.exchangeSampleInBall s (row, challenges digest)).1.toList

/-- Native Algorithm 29 on the modified raw SHAKE256 oracle returns the supplied sparse
challenge whenever the original byte row succeeds, with exactly the original exhaustion event. -/
theorem Xofs.sampleInBall_withSparseDigestChallenges (H : Xofs) (s : Level)
    (rows : BitString (8 * digestBytes s) → FixedBytes 221)
    (challenges : BitString (8 * digestBytes s) → ChallengeRow.Target s)
    (digest : FixedBytes (digestBytes s)) :
    let d := Keccak.fixedBytesEquivBitsLE _ digest
    (H.withSparseDigestChallenges s rows challenges).sampleInBall s digest.toList =
      (sampleInBallBytes s (rows d).toList).map fun _ => (challenges d).val := by
  intro d
  have bits := Keccak.ofFn_fixedBytesEquivBitsLE digest
  change List.ofFn d = _ at bits
  have read : (H.withSparseDigestChallenges s rows challenges).h256.readBytes digest.toList 221 =
      (ChallengeRow.exchangeSampleInBall s (rows d, challenges d)).1.toList := by
    simp only [withSparseDigestChallenges, withPrefixLists, ExtendableOutput.readBytes,
      ← bits, List.length_ofFn, ↓reduceIte, BitString.ofList_ofFn,
      funext (Vector.get_ofFn _),
      ExtendableOutput.withPrefixes, ExtendableOutput.readWithPrefix,
      List.take_of_length_le (FixedBytes.length_toList _).le, FixedBytes.length_toList,
      List.drop_eq_nil_of_le (H.h256.length_read ..).le, List.append_nil]
  unfold Xofs.sampleInBall
  rw [read]
  cases h : sampleInBallBytes s (rows d).toList with
  | none => rw [ChallengeRow.exchangeSampleInBall_of_none h, h]; rfl
  | some c => exact (ChallengeRow.exchangeSampleInBall_of_some h _).1

private theorem uniform_exchangedRowBits (s : Level) :
    (PMF.uniformOfFintype (DigestWord s → FixedBytes 221)).bind (fun rows =>
      (PMF.uniformOfFintype (DigestWord s → ChallengeRow.Target s)).map fun c x =>
        Keccak.fixedBytesEquivBitsLE 221
          (ChallengeRow.exchangeSampleInBall s (rows x, c x)).1) =
      PMF.uniformOfFintype (DigestWord s → BitString (8 * 221)) := by
  let split := Equiv.arrowProdEquivProdArrow (DigestWord s)
    (fun _ => FixedBytes 221) (fun _ => ChallengeRow.Target s)
  let swap := Equiv.piCongrRight (fun _ : DigestWord s => ChallengeRow.exchangeSampleInBall s)
  let pack := Equiv.piCongrRight (fun _ : DigestWord s => Keccak.fixedBytesEquivBitsLE 221)
  exact PMF.uniformOfFintype_bind_map_fst_equiv
    ((split.symm.trans (swap.trans split)).trans (Equiv.prodCongr pack (Equiv.refl _)))

/-- With independent uniform seed rows and sparse challenges at all digest addresses,
the complete programmed raw oracle pair is distributed as the original finite random XOFs. -/
theorem Xofs.uniformPrefixes_sparseDigestChallenges (base : Xofs) (s : Level) {a b : ℕ}
    (ha : 8 * digestBytes s ≤ a) (hb : 221 ≤ b) :
    ((base.uniformPrefixes a b).bind fun H =>
      (PMF.uniformOfFintype (BitString (8 * digestBytes s) → FixedBytes 221)).bind fun rows =>
        (PMF.uniformOfFintype (BitString (8 * digestBytes s) → ChallengeRow.Target s)).map fun c =>
          H.withSparseDigestChallenges s rows c) = base.uniformPrefixes a b := by
  have law := congrArg (PMF.map Prod.snd)
    (base.uniformPrefixes_prefixRegister (8 * digestBytes s) 221 ha hb)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at law
  rw [show (fun x : Xofs => x) = id from rfl, PMF.map_id] at law
  refine Eq.trans ?_ law
  apply congrArg (PMF.bind _ ·)
  funext H
  have e := congrArg (PMF.map (H.withPrefixRegister (8 * digestBytes s) 221))
    (uniform_exchangedRowBits s)
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, withSparseDigestChallenges,
    funext (Vector.get_ofFn _), withPrefixLists_toList] using e

/-- The entire strong-forgery experiment can draw the digest-indexed sparse challenges before
setup. The key generator, signing service, coherent raw queries and verifier use the same XOFs. -/
theorem QuantumSigningForger.randomPrefixGame_eq_sparseDigestChallenges (C : QuantumSigningForger)
    (base : Xofs) (s : Level) {a b : ℕ} (ha : 8 * digestBytes s ≤ a) (hb : 221 ≤ b) :
    C.randomPrefixGame s base a b =
      (base.uniformPrefixes a b).bind fun H =>
        (PMF.uniformOfFintype (BitString (8 * digestBytes s) → FixedBytes 221)).bind fun rows =>
          (PMF.uniformOfFintype (BitString (8 * digestBytes s) → ChallengeRow.Target s)).bind
            fun c => C.forgeryGame (H.withSparseDigestChallenges s rows c) s := by
  have law := congrArg (PMF.bind · (fun H => C.forgeryGame H s))
    (base.uniformPrefixes_sparseDigestChallenges s ha hb)
  simpa only [randomPrefixGame, PMF.bind_bind, PMF.bind_map, Function.comp_def] using law.symm

/-- A sparse challenge in an XOR response register. The first 256 bits mark its nonzero
coefficients and the next 256 bits mark its negative coefficients, both in coefficient order. -/
def ChallengeRow.Target.responseBits {s : Level} (c : ChallengeRow.Target s) : BitString 512 :=
  Fin.append (fun i : Fin 256 => decide (c.val i ≠ 0))
    (fun i : Fin 256 => decide (c.val i = -1))

private def responsePolynomial (v : BitString 512) : Poly := fun i =>
  if v (Fin.castAdd 256 i) then if v (Fin.natAdd 256 i) then -1 else 1 else 0

private theorem responsePolynomial_bits {s : Level} (c : ChallengeRow.Target s) :
    responsePolynomial c.responseBits = c.val := by
  funext i
  simp only [responsePolynomial, ChallengeRow.Target.responseBits, Fin.append_left,
    Fin.append_right, decide_eq_true_eq]
  by_cases h : c.val i = 0
  · simp [h]
  · simpa only [h, ne_eq, not_false_eq_true, ↓reduceIte] using c.coeff_of_ne i h

private def asTarget (s : Level) (p : Poly) : Option (ChallengeRow.Target s) :=
  if h : InBall s.params.τ p then some ⟨p, h⟩ else none

private theorem asTarget_val {s : Level} (c : ChallengeRow.Target s) :
    asTarget s c.val = some c := dite_eq_left c.property

/-- Compute a native raw SHAKE reply from the value loaded from the sparse digest oracle.
Rows, the background XOFs and the wire address determine the rest of the response. -/
def Xofs.sparseDigestResponse (H : Xofs) (s : Level)
    (rows : BitString (8 * digestBytes s) → FixedBytes 221) (a b : ℕ)
    (x : BitString (a + 2)) (v : BitString 512) : BitString (8 * b) :=
  (H.withPrefixLists (8 * digestBytes s) fun _ =>
    -- Reading the decoded digest at many indices can traverse the raw address repeatedly.
    let address := (Vector.ofFn x).get
    let digest := (Vector.ofFn (Xofs.prefixLookup (8 * digestBytes s) address)).get
    let row : FixedBytes 221 := (Vector.ofFn (rows digest)).get
    let bits := (Vector.ofFn v).get
    match asTarget s (responsePolynomial bits) with
    | none => row.toList
    | some c => (ChallengeRow.exchangeSampleInBall s (row, c)).1.toList).queryTable a b x

/-- Two coherent XOR queries to the digest-indexed sparse polynomial oracle implement a
placed native raw SHAKE query on arbitrary superpositions and clean both scratch registers. -/
theorem Xofs.xorQuery_withSparseDigestChallenges (H : Xofs) (s : Level)
    (rows : BitString (8 * digestBytes s) → FixedBytes 221)
    (c : BitString (8 * digestBytes s) → ChallengeRow.Target s) (a b m : ℕ)
    (wires : Fin (a + 2 + 8 * b) ↪ Fin m) (ψ : Qubits m) :
    runValue addStep (lookupXorSteps wires (Xofs.prefixLookup (8 * digestBytes s))
      (H.sparseDigestResponse s rows a b)) (cleanLookupState ψ) (fun d => (c d).responseBits) 2 =
      cleanLookupState ((xorQuery ((H.withSparseDigestChallenges s rows c).queryTable a b)
        wires).eval ψ) := by
  rw [runValue_lookupXorSteps]
  unfold Xofs.withSparseDigestChallenges
  rw [Xofs.queryTable_withPrefixLists H]
  simp only [sparseDigestResponse, funext (Vector.get_ofFn _),
    responsePolynomial_bits, asTarget_val]

end Cslib.Crypto.MLDSA.FIPS204

end
