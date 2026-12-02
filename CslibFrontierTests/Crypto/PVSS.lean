/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.SecretSharing.PVSS

/-!
# Tests for the interactive algebraic lemmas on Schoenmakers' PVSS construction

Executable `decide` checks (zero `native_decide`) and theorem instantiations for
`CslibFrontier.Crypto.Protocols.SecretSharing.PVSS`:

1. **`(2, 3)` over `ZMod 11` with distinct generators (`g = 2`, `h = 3`):** concrete `deal` /
   `evalCommit`, executable Chaum–Pedersen DLEQ checks (`dealCheck`, `decryptCheck`) bridged to
   `SigmaProtocol.chaumPedersen.Accepts`, Lagrange reconstruction across every 2-of-3 subset
   (`{0, 1}`, `{0, 2}`, `{1, 2}`), and immunity to a corrupted third decrypted share outside `s`.
   The same-generator setup `h = g = 2` is an algebraic boundary case, not a PVSS instance: there
   `deal` discloses `commit 0 = secret • g`, which equals the reconstructed value.
2. **Concrete soundness extraction and coalition shares:** `DleqFork` witnesses on `{0, 1}`
   driving `extract_poly_of_dleq`, `extract_poly_unique_of_ne_zero`, and
   `reconstruct_verified_eq_secret_smul`, plus the uniform coalition shares
   (`Shamir.uniformOfFintype_map_restrict_share`) and the coalition-share realization
   `pvss_algebraic_hiding`.
3. **`(3, 4)` PVSS over `ZMod 7` (`t = 2`, `g = 2`, `h = 3`):** three-party threshold
   reconstruction across distinct subsets and matching `(t = 2)`-coalition hiding views across
   distinct secrets.
4. **Negative boundary witnesses:** tampered encrypted shares (`Y 0`), tampered decrypted shares
   (`S 0`), and `sk 0 = 0` degeneracy allowing arbitrary decrypted shares to pass `decryptCheck`.
-/

namespace CslibFrontierTests.Crypto.PVSS

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.PVSS
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability

public section

scoped instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
scoped instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Concrete `(2, 3)` PVSS over `ZMod 11` -/

/-- Challenge embedding for `ZMod 11` Chaum–Pedersen checks. -/
@[expose] def iota11 : ZMod 11 ↪ ZMod 11 := Function.Embedding.refl (ZMod 11)

/-- Shamir `(2, 3)` parameters over `ZMod 11` at points `1, 2, 3`. -/
@[expose] def shamir23 : Shamir.Params (ZMod 11) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 11)
  point_injective := by decide
  point_nonzero := by decide

/-- Distinct-generator `(2, 3)` PVSS setup (`g = 2`, `h = 3`) over `ZMod 11`. -/
@[expose] def setup23 : Setup 11 (Fin 3) (ZMod 11) where
  shamir := shamir23
  g := 2
  h := 3

/-- The same-generator boundary setup (`h = g = 2`) over `ZMod 11`: not a PVSS instance, since
`deal` discloses `commit 0 = secret • g`, which is the reconstructed value `secret • h`. -/
@[expose] def setup23Single : Setup 11 (Fin 3) (ZMod 11) where
  shamir := shamir23
  g := 2
  h := 2

/-- Party secret keys for the `(2, 3)` test instance. -/
@[expose] def sk23 : Fin 3 → ZMod 11 := ![2, 5, 7]

/-- Party public keys under `setup23.h`. -/
@[expose] def pk23 : Fin 3 → ZMod 11 := fun i => sk23 i • setup23.h

/-- Tail polynomial coefficient `![3]` for sharing secret `4` in `(2, 3)` PVSS. -/
@[expose] def rand23 : Fin shamir23.threshold → ZMod 11 := ![3]

/-- Concrete `(2, 3)` dealing of secret `4` with `rand23`. -/
@[expose] def dealing23 : Dealing setup23 := deal setup23 pk23 rand23 4

/-- Honest decrypted shares for the `(2, 3)` test instance. -/
@[expose] def decShares23 : Fin 3 → ZMod 11 :=
  fun i => decryptShare (sk23 i) (dealing23.encShare i)

/-- Party public keys under the same-generator boundary setup `setup23Single`. -/
@[expose] def pk23Single : Fin 3 → ZMod 11 := fun i => sk23 i • setup23Single.h

/-- Concrete same-generator boundary dealing of secret `4`. -/
@[expose] def dealing23Single : Dealing setup23Single := deal setup23Single pk23Single rand23 4

/-- Honest decrypted shares under the same-generator boundary setup `setup23Single`. -/
@[expose] def decShares23Single : Fin 3 → ZMod 11 :=
  fun i => decryptShare (sk23 i) (dealing23Single.encShare i)

/-- Distinct-generator commitments, share-commitment evaluations, and encrypted shares match
direct arithmetic over `ZMod 11`. -/
example :
    dealing23.commit 0 = 8 ∧
      dealing23.commit 1 = 6 ∧
      evalCommit setup23 dealing23.commit 0 = 3 ∧
      evalCommit setup23 dealing23.commit 1 = 9 ∧
      evalCommit setup23 dealing23.commit 2 = 4 ∧
      dealing23.encShare 0 = 9 ∧
      dealing23.encShare 1 = 7 ∧
      dealing23.encShare 2 = 9 := by
  decide

/-- First distribution DLEQ transcript for party `0` (`c = 1`). -/
@[expose] def dealTr0A : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(10, 8), 1, 1⟩

/-- Second distribution DLEQ transcript for party `0` (`c = 2`). -/
@[expose] def dealTr0B : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(10, 8), 2, 8⟩

/-- First distribution DLEQ transcript for party `1` (`c = 1`). -/
@[expose] def dealTr1A : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(6, 1), 1, 2⟩

/-- Second distribution DLEQ transcript for party `1` (`c = 2`). -/
@[expose] def dealTr1B : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(6, 1), 2, 1⟩

/-- First decryption DLEQ transcript for party `0` (`c = 1`). -/
@[expose] def decTr0A : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(1, 7), 1, 6⟩

/-- Second decryption DLEQ transcript for party `0` (`c = 2`). -/
@[expose] def decTr0B : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(1, 7), 2, 8⟩

/-- First decryption DLEQ transcript for party `1` (`c = 1`). -/
@[expose] def decTr1A : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(3, 8), 1, 6⟩

/-- Second decryption DLEQ transcript for party `1` (`c = 2`). -/
@[expose] def decTr1B : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(3, 8), 2, 0⟩

/-- Concrete Chaum–Pedersen distribution and decryption transcripts verify via `decide`. -/
example :
    dealCheck iota11 setup23 pk23 dealing23 0 dealTr0A = true ∧
      dealCheck iota11 setup23 pk23 dealing23 0 dealTr0B = true ∧
      dealCheck iota11 setup23 pk23 dealing23 1 dealTr1A = true ∧
      dealCheck iota11 setup23 pk23 dealing23 1 dealTr1B = true ∧
      decryptCheck iota11 setup23 (pk23 0) (dealing23.encShare 0)
        (decShares23 0) decTr0A = true ∧
      decryptCheck iota11 setup23 (pk23 0) (dealing23.encShare 0)
        (decShares23 0) decTr0B = true ∧
      decryptCheck iota11 setup23 (pk23 1) (dealing23.encShare 1)
        (decShares23 1) decTr1A = true ∧
      decryptCheck iota11 setup23 (pk23 1) (dealing23.encShare 1)
        (decShares23 1) decTr1B = true := by
  decide +kernel

/-- Executable `dealCheck` / `decryptCheck` bridge directly to `(chaumPedersen _ _).Accepts`. -/
theorem concrete23_transcripts_accept :
    (chaumPedersen iota11 setup23.g).Accepts
        (dealStatement setup23 pk23 dealing23 0)
        dealTr0A.commit dealTr0A.challenge dealTr0A.response ∧
      (chaumPedersen iota11 setup23.h).Accepts
        (decryptStatement (pk23 0) (dealing23.encShare 0) (decShares23 0))
        decTr0A.commit decTr0A.challenge decTr0A.response := by
  refine ⟨?_, ?_⟩
  · exact (dealCheck_eq_accepts iota11 setup23 pk23 dealing23 0 dealTr0A).mp (by decide)
  · exact (decryptCheck_eq_accepts iota11 setup23 (pk23 0) (dealing23.encShare 0)
      (decShares23 0) decTr0A).mp (by decide +kernel)

/-- Decrypted share vector matching `decShares23` on `{0, 1}` with corrupted value `9` at `2`. -/
@[expose] def badOuterDec23 : Fin 3 → ZMod 11 := fun i => if i = 2 then 9 else decShares23 i

/-- All three 2-of-3 subsets reconstruct `4 • 3 = 1 : ZMod 11`, and replacing party `2`'s
decrypted share with a malformed value `9` does not affect reconstruction on `{0, 1}`. In the
same-generator boundary case, the reconstructed value is the published `commit 0`. -/
example :
    reconstructShares setup23 {0, 1} decShares23 = (4 : ZMod 11) • setup23.h ∧
      reconstructShares setup23 {0, 2} decShares23 = (4 : ZMod 11) • setup23.h ∧
      reconstructShares setup23 {1, 2} decShares23 = (4 : ZMod 11) • setup23.h ∧
      reconstructShares setup23 {0, 1} badOuterDec23 = (4 : ZMod 11) • setup23.h ∧
      reconstructShares setup23Single {0, 1} decShares23Single = dealing23Single.commit 0 := by
  decide +kernel

/-- Rewinding distribution DLEQ forks for authorized subset `{0, 1}`. -/
@[expose] def dealFork23 (i : ({0, 1} : Finset (Fin 3))) : DleqFork (ZMod 11) (ZMod 11) 11 :=
  if i.val = 0 then ⟨(10, 8), 1, 1, 2, 8, by decide⟩ else ⟨(6, 1), 1, 2, 2, 1, by decide⟩

/-- Rewinding decryption DLEQ forks for authorized subset `{0, 1}`. -/
@[expose] def decFork23 (i : ({0, 1} : Finset (Fin 3))) : DleqFork (ZMod 11) (ZMod 11) 11 :=
  if i.val = 0 then ⟨(1, 7), 1, 6, 2, 8, by decide⟩ else ⟨(3, 8), 1, 6, 2, 0, by decide⟩

private lemma dealFork23_accepts (i : ({0, 1} : Finset (Fin 3))) :
    DleqFork.AcceptsOn iota11 setup23.g (dealStatement setup23 pk23 dealing23 i.val)
      (dealFork23 i) := by
  rcases i with ⟨i, hi⟩
  fin_cases i
  · refine ⟨(dealCheck_eq_accepts iota11 setup23 pk23 dealing23 0 dealTr0A).mp (by decide),
      (dealCheck_eq_accepts iota11 setup23 pk23 dealing23 0 dealTr0B).mp (by decide)⟩
  · refine ⟨(dealCheck_eq_accepts iota11 setup23 pk23 dealing23 1 dealTr1A).mp (by decide),
      (dealCheck_eq_accepts iota11 setup23 pk23 dealing23 1 dealTr1B).mp (by decide)⟩
  · simp at hi

private lemma decFork23_accepts (i : ({0, 1} : Finset (Fin 3))) :
    DleqFork.AcceptsOn iota11 setup23.h
      (decryptStatement (pk23 i.val) (dealing23.encShare i.val) (badOuterDec23 i.val))
      (decFork23 i) := by
  rcases i with ⟨i, hi⟩
  fin_cases i
  · refine ⟨(decryptCheck_eq_accepts iota11 setup23 (pk23 0) (dealing23.encShare 0)
        (badOuterDec23 0) decTr0A).mp (by decide +kernel),
      (decryptCheck_eq_accepts iota11 setup23 (pk23 0) (dealing23.encShare 0)
        (badOuterDec23 0) decTr0B).mp (by decide +kernel)⟩
  · refine ⟨(decryptCheck_eq_accepts iota11 setup23 (pk23 1) (dealing23.encShare 1)
        (badOuterDec23 1) decTr1A).mp (by decide +kernel),
      (decryptCheck_eq_accepts iota11 setup23 (pk23 1) (dealing23.encShare 1)
        (badOuterDec23 1) decTr1B).mp (by decide +kernel)⟩
  · simp at hi

/-- End-to-end extraction and verified reconstruction theorem instantiation: `extract_poly_of_dleq`
uniquely extracts `polyVec shamir23 rand23 4` and `reconstruct_verified_eq_secret_smul` recovers
`4 • 3` despite `badOuterDec23 2 = 9`. -/
theorem concrete23_soundness_and_verified_reconstruct :
    (∃ a : Fin 2 → ZMod 11,
        a = polyVec shamir23 rand23 4 ∧ (∀ j, dealing23.commit j = a j • setup23.g)) ∧
      reconstructShares setup23 {0, 1} badOuterDec23 = (4 : ZMod 11) • setup23.h := by
  have hs : Shamir.authorized shamir23 ({0, 1} : Finset (Fin 3)) := by
    change shamir23.threshold + 1 ≤ ({0, 1} : Finset (Fin 3)).card
    decide
  obtain ⟨a, ha_comm, _⟩ := extract_poly_of_dleq iota11 setup23 pk23 dealing23 hs
    dealFork23 dealFork23_accepts
  have ha_eq : a = polyVec shamir23 rand23 4 :=
    extract_poly_unique_of_ne_zero setup23 (by decide) dealing23 ha_comm (fun _ => rfl)
  refine ⟨⟨a, ha_eq, ha_comm⟩, ?_⟩
  have hrec := reconstruct_verified_eq_secret_smul iota11 setup23 (by decide) pk23 dealing23 a
    ha_comm hs badOuterDec23 (fun i hi => by fin_cases i <;> decide)
    dealFork23 dealFork23_accepts decFork23 decFork23_accepts
  rw [hrec, ha_eq]
  rfl

/-- For the singleton coalition `{0}` of `setup23`: its raw share has the same (uniform) law for
any two secrets, and the coalition-share realization `pvss_algebraic_hiding` realizes any
prescribed encrypted share. -/
theorem concrete23_threshold_privacy (secret₁ secret₂ : ZMod 11)
    (σ : ({0} : Finset (Fin 3)) → ZMod 11) :
    (PMF.uniformOfFintype (Shamir.Randomness shamir23)).map
        (fun r (i : ({0} : Finset (Fin 3))) =>
          evalPoly shamir23 (polyVec shamir23 r secret₁) i.val) =
      (PMF.uniformOfFintype (Shamir.Randomness shamir23)).map
        (fun r (i : ({0} : Finset (Fin 3))) =>
          evalPoly shamir23 (polyVec shamir23 r secret₂) i.val) ∧
      (deal setup23 pk23
          (Shamir.interpCoeffs shamir23 {0} (by decide) secret₁ σ) secret₁).encShare 0 =
        σ ⟨0, by decide⟩ • pk23 0 := by
  refine ⟨?_, ?_⟩
  · simp_rw [evalPoly_polyVec_eq_share]
    exact (Shamir.uniformOfFintype_map_restrict_share shamir23 {0} (by decide) secret₁).trans
      (Shamir.uniformOfFintype_map_restrict_share shamir23 {0} (by decide) secret₂).symm
  · exact (pvss_algebraic_hiding setup23 pk23 {0} (by decide) secret₁ σ 0 (by decide)).right.right

/-! ### 2. Concrete `(3, 4)` PVSS over `ZMod 7` -/

/-- Shamir `(3, 4)` parameters over `ZMod 7` at points `1, 2, 3, 4`. -/
@[expose] def shamir34 : Shamir.Params (ZMod 7) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 7)
  point_injective := by decide
  point_nonzero := by decide

/-- Concrete `(3, 4)` PVSS setup (`g = 2`, `h = 3`) over `ZMod 7`. -/
@[expose] def setup34 : Setup 7 (Fin 4) (ZMod 7) where
  shamir := shamir34
  g := 2
  h := 3

/-- Party secret keys for the `(3, 4)` test instance. -/
@[expose] def sk34 : Fin 4 → ZMod 7 := ![2, 3, 4, 5]

/-- Party public keys under `setup34.h`. -/
@[expose] def pk34 : Fin 4 → ZMod 7 := fun i => sk34 i • setup34.h

/-- Tail polynomial coefficients `![1, 2]` for sharing secret `5` in `(3, 4)` PVSS. -/
@[expose] def rand34 : Fin shamir34.threshold → ZMod 7 := ![1, 2]

/-- Concrete `(3, 4)` dealing of secret `5` with `rand34`. -/
@[expose] def dealing34 : Dealing setup34 := deal setup34 pk34 rand34 5

/-- Honest decrypted shares for the `(3, 4)` test instance. -/
@[expose] def decShares34 : Fin 4 → ZMod 7 :=
  fun i => decryptShare (sk34 i) (dealing34.encShare i)

/-- Three-party Lagrange reconstruction over `ZMod 7` recovers `5 • 3 = 1 : ZMod 7`, while a
second secret (`secret = 0`, `r' = ![5, 3]`) realizes identical shares at `{0, 1}`. -/
example :
    reconstructShares setup34 {0, 1, 2} decShares34 = (5 : ZMod 7) • setup34.h ∧
      reconstructShares setup34 {0, 2, 3} decShares34 = (5 : ZMod 7) • setup34.h ∧
      reconstructShares setup34 {1, 2, 3} decShares34 = (5 : ZMod 7) • setup34.h ∧
      evalPoly shamir34 (polyVec shamir34 rand34 5) 0 =
        evalPoly shamir34 (polyVec shamir34 ![5, 3] 0) 0 ∧
      evalPoly shamir34 (polyVec shamir34 rand34 5) 1 =
        evalPoly shamir34 (polyVec shamir34 ![5, 3] 0) 1 := by
  decide +kernel

/-! ### 3. Negative Boundary Witnesses -/

/-- Malformed dealing keeping `dealing23.commit` while corrupting `encShare 0` to `10`. -/
@[expose] def badEncDealing23 : Dealing setup23 where
  commit := dealing23.commit
  encShare i := if i = 0 then 10 else dealing23.encShare i

/-- Trivial zero-commitment transcript at challenge `1` for `sk = 0` degeneracy. -/
@[expose] def trZeroDegeneracyA : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(0, 0), 1, 0⟩

/-- Trivial zero-commitment transcript at challenge `2` for `sk = 0` degeneracy. -/
@[expose] def trZeroDegeneracyB : DleqTranscript (ZMod 11) (ZMod 11) 11 := ⟨(0, 0), 2, 0⟩

/-- Tampered encrypted share `Y 0 = 10` (`≠ 9`) and tampered decrypted share `S 0 = 3` (`≠ 10`)
are rejected by `dealCheck` / `decryptCheck`; when `sk 0 = 0`, `pk 0 = 0` and `Y 0 = 0` allow BOTH
distinct values `0` and `9` to pass `decryptCheck` under the zero commitment. -/
example :
    dealCheck iota11 setup23 pk23 badEncDealing23 0 dealTr0A = false ∧
      decryptCheck iota11 setup23 (pk23 0) (dealing23.encShare 0) 3 decTr0A = false ∧
      ((0 : ZMod 11) • setup23.h = 0 ∧
        (7 : ZMod 11) • ((0 : ZMod 11) • setup23.h) = 0 ∧
        decryptCheck iota11 setup23 0 0 0 trZeroDegeneracyA = true ∧
        decryptCheck iota11 setup23 0 0 9 trZeroDegeneracyA = true ∧
        decryptCheck iota11 setup23 0 0 9 trZeroDegeneracyB = true) := by
  decide

/-- No Chaum–Pedersen fork can exist for tampered encrypted share `badEncDealing23.encShare 0 = 10`
while keeping `dealing23.commit`. -/
theorem badEncShare_no_fork (fork : DleqFork (ZMod 11) (ZMod 11) 11) :
    ¬ DleqFork.AcceptsOn iota11 setup23.g (dealStatement setup23 pk23 badEncDealing23 0) fork := by
  intro hacc
  have henc := encShare_eq_of_dleq iota11 setup23 (by decide) pk23 badEncDealing23
    (polyVec shamir23 rand23 4) (fun _ => rfl) 0 fork hacc
  revert henc
  decide

/-- No Chaum–Pedersen fork can exist for tampered decrypted share `3` against `(pk23 0, Y 0)`. -/
theorem badDecShare_no_fork (fork : DleqFork (ZMod 11) (ZMod 11) 11) :
    ¬ DleqFork.AcceptsOn iota11 setup23.h
      (decryptStatement (pk23 0) (dealing23.encShare 0) 3) fork := by
  intro hacc
  have hdec := decShare_eq_of_dleq iota11 setup23 (by decide : pk23 0 ≠ 0)
    (evalPoly shamir23 (polyVec shamir23 rand23 4) 0) (dealing23.encShare 0) 3
    (by decide) fork hacc
  revert hdec
  decide

/-- Concrete instantiation of `sk_zero_degeneracy` showing an arbitrary fake decrypted share `9`
always has a valid accepting Chaum–Pedersen transcript when `sk = 0`. -/
theorem concrete_sk_zero_degeneracy :
    (0 : ZMod 11) • setup23.h = 0 ∧
      (7 : ZMod 11) • ((0 : ZMod 11) • setup23.h) = 0 ∧
      decryptShare (0 : ZMod 11) 0 = (0 : ZMod 11) ∧
      ∃ tz ∈ ((chaumPedersen iota11 setup23.h).transcript (0 : ZMod 11)
        (decryptStatement ((0 : ZMod 11) • setup23.h)
          ((7 : ZMod 11) • ((0 : ZMod 11) • setup23.h)) (9 : ZMod 11)) 1).support,
        (chaumPedersen iota11 setup23.h).Accepts
          (decryptStatement ((0 : ZMod 11) • setup23.h)
            ((7 : ZMod 11) • ((0 : ZMod 11) • setup23.h)) (9 : ZMod 11)) tz.fst 1 tz.snd := by
  have hsupp : ((chaumPedersen iota11 setup23.h).transcript (0 : ZMod 11)
      (decryptStatement ((0 : ZMod 11) • setup23.h)
        ((7 : ZMod 11) • ((0 : ZMod 11) • setup23.h)) (9 : ZMod 11)) 1).support.Nonempty :=
    PMF.support_nonempty _
  obtain ⟨tz, htz⟩ := hsupp
  obtain ⟨h1, h2, h3, hacc⟩ := sk_zero_degeneracy iota11 setup23 7 (9 : ZMod 11) 1 htz
  exact ⟨h1, h2, h3, tz, htz, hacc⟩

end

end CslibFrontierTests.Crypto.PVSS
