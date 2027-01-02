/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Defs
import Mathlib.Tactic.Abel

/-!
# Salted Traceable Ring Signatures: Correctness, Tracing, Soundness, and HVZK Algebra

Exact algebraic properties of the salted Fujisaki-Suzuki traceable ring signature defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Defs`:

* `trsPoint_ne_zero`, `trsPoint_injective`, `trsTagPoint_eq_lineEval`,
  `trsLineEval_injective_left`, `trsLineEval_self`, `trsTagPoint_signSlope_self`: affine tag-curve
  and interpolation-line identities.
* `saltedTrsVerify_sign`: exact verification correctness for every signer, oracle, salt, and coins.
* `saltedTrsTrace_hits_ge_two_iff`: equivalence between `(a0_1, a1_1) = (a0_2, a1_2)` and having
  at least two matching tag-curve indices when `2 <= n < q`.
* `saltedTrsTrace_sign_sign_same_msg`, `saltedTrsTrace_sign_sign_diff_msg`,
  `saltedTrsTrace_sign_sign_diff_signer`, `saltedTrsTrace_sign_sign_diff_signer_same_msg`: exact
  tracing correctness for `linked`, `accused`, and `independent`.
* `SaltedTRSBindsAt`, `SaltedTRSBinds`, `saltedTrsBinds_sign`, `saltedTrs_specialSoundness`,
  `saltedTrs_unique_chal_of_not_binds`, `saltedTrsTrace_ne_independent_of_binds_same`,
  `exists_not_binds_of_pairwise_independent`: binding, 2-special soundness, unique bad challenge,
  and `(n + 1)`-signature pigeonhole soundness.
* `saltedTrsSimSignEquiv`: exact special-HVZK coin bijection.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

variable {Salt Issue M G : Type} {q n : ℕ}

/-! ### Interpolation Points and Affine Tag Curves -/

/-- Every interpolation point `trsPoint q i` is nonzero when `n < q`. -/
public theorem trsPoint_ne_zero (hnq : n < q) (i : Fin n) : trsPoint q i ≠ 0 := by
  have : NeZero q := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [trsPoint, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
  omega

/-- Distinct ring indices map to distinct interpolation points when `n < q`. -/
public theorem trsPoint_injective (hnq : n < q) : Function.Injective (trsPoint q (n := n)) := by
  have : NeZero q := ⟨by omega⟩
  intro i j hij
  have hv := congrArg ZMod.val hij
  rw [trsPoint, trsPoint, ZMod.val_natCast_of_lt (by omega),
    ZMod.val_natCast_of_lt (by omega)] at hv
  exact Fin.ext (by omega)

section GroupAlgebra

variable [AddCommGroup G] [Module (ZMod q) G]

/-- If `sigma j = a0 + alpha j * a1 = tj`, then `sigma i = trsLineEval q i j a0 tj`. -/
public theorem trsTagPoint_eq_lineEval [Fact q.Prime] (hnq : n < q) {a0 a1 tj : G}
    (i j : Fin n) (hj : trsTagPoint q a0 a1 j = tj) :
    trsTagPoint q a0 a1 i = trsLineEval q i j a0 tj := by
  have hne : trsPoint q j ≠ 0 := trsPoint_ne_zero hnq j
  have ha1 : a1 = (trsPoint q j)⁻¹ • (tj - a0) := by
    rw [← hj, trsTagPoint, add_sub_cancel_left, inv_smul_smul₀ hne]
  rw [trsTagPoint, trsLineEval, ha1, smul_smul, smul_sub, sub_smul, one_smul]
  abel

/-- For `i != j`, `a0 |-> trsLineEval q i j a0 tj` is injective (at most one `a0` hits any target
point). -/
public theorem trsLineEval_injective_left [Fact q.Prime] (hnq : n < q) {i j : Fin n}
    (hij : i ≠ j) (tj : G) : Function.Injective (fun a0 : G => trsLineEval q i j a0 tj) := by
  have hne : 1 - trsPoint q i * (trsPoint q j)⁻¹ ≠ 0 := by
    intro h
    exact hij (trsPoint_injective hnq (eq_of_mul_inv_eq_one (sub_eq_zero.mp h).symm))
  intro x y hxy
  have hsub : (1 - trsPoint q i * (trsPoint q j)⁻¹) • (x - y) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact add_right_cancel hxy
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hne)

/-- At `i = j`, `trsLineEval q i i a0 tj = tj`. -/
@[simp] public theorem trsLineEval_self [Fact q.Prime] (hnq : n < q) (i : Fin n) (a0 tj : G) :
    trsLineEval q i i a0 tj = tj := by
  rw [trsLineEval, mul_inv_cancel₀ (trsPoint_ne_zero hnq i), sub_self, zero_smul, zero_add,
    one_smul]

/-- Evaluating the honest signer's tag curve at its own index `pi` gives `sk * h`. -/
@[simp] public theorem trsTagPoint_signSlope_self [Fact q.Prime] (hnq : n < q) (h a0 : G)
    (π : Fin n) (sk : ZMod q) : trsTagPoint q a0 (trsSignSlope h a0 π sk) π = sk • h := by
  rw [trsTagPoint, trsSignSlope, smul_inv_smul₀ (trsPoint_ne_zero hnq π), add_sub_cancel]

/-! ### Exact Verification Correctness -/

/-- Reconstructed `commitG` of `trsFinishSig` equals `trsPreCommitG` when `tag.ring pi = sk * g`. -/
public theorem trsCommitG_finishSig (g : G) (tag : SaltedTRSTag Issue G n) {π : Fin n}
    {sk : ZMod q} (hπ : tag.ring π = sk • g) (a1 : G) (coins : SaltedTRSSignCoins q n)
    (c : ZMod q) :
    trsCommitG g tag (trsFinishSig a1 π sk coins c) = trsPreCommitG g tag π coins := by
  funext i
  by_cases hi : i = π
  · subst hi
    simp only [trsCommitG, trsFinishSig, trsPreCommitG, ↓reduceIte, Function.update_self, hπ,
      sub_smul, mul_smul, sub_add_cancel]
  · simp only [trsCommitG, trsFinishSig, trsPreCommitG, hi, ↓reduceIte, Function.update_of_ne hi]

/-- Reconstructed `commitH` of `trsFinishSig` equals `trsPreCommitH` when `sigma pi = sk * h`. -/
public theorem trsCommitH_finishSig (h a0 a1 : G) {π : Fin n} {sk : ZMod q}
    (hπ : trsTagPoint q a0 a1 π = sk • h) (coins : SaltedTRSSignCoins q n) (c : ZMod q) :
    trsCommitH h a0 (trsFinishSig a1 π sk coins c) = trsPreCommitH h a0 a1 π coins := by
  funext i
  by_cases hi : i = π
  · subst hi
    simp only [trsCommitH, trsFinishSig, trsPreCommitH, ↓reduceIte, Function.update_self, hπ,
      sub_smul, mul_smul, sub_add_cancel]
  · simp only [trsCommitH, trsFinishSig, trsPreCommitH, hi, ↓reduceIte, Function.update_of_ne hi]

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Challenges of `trsFinishSig` sum to the master challenge `c`. -/
public theorem sum_chal_finishSig (a1 : G) (π : Fin n) (sk : ZMod q)
    (coins : SaltedTRSSignCoins q n) (c : ZMod q) :
    ∑ i : Fin n, (trsFinishSig a1 π sk coins c).chal i = c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)]
  simp only [trsFinishSig, Function.update_self]
  rw [Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
    sub_add_cancel]

/-- **Verification correctness.** Any honest signature at position `pi` with `tag.ring pi = sk * g`
passes verification for every oracle `H`, salt `a`, issue tag, message, and signing coins. -/
public theorem saltedTrsVerify_sign [Fact q.Prime] (hnq : n < q) (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) {π : Fin n} {sk : ZMod q} (hπ : tag.ring π = sk • g)
    (coins : SaltedTRSSignCoins q n) :
    saltedTrsVerify g H a tag m (saltedTrsSign g H a tag m π sk coins) = true := by
  unfold saltedTrsVerify saltedTrsSign
  dsimp only
  rw [decide_eq_true_iff]
  change trsChal H a tag m _ (trsCommitG g tag (trsFinishSig _ π sk coins _))
      (trsCommitH _ _ (trsFinishSig _ π sk coins _)) =
    ∑ i : Fin n, (trsFinishSig _ π sk coins _).chal i
  rw [trsCommitG_finishSig g tag hπ,
    trsCommitH_finishSig _ _ _ (trsTagPoint_signSlope_self hnq _ _ π sk), sum_chal_finishSig]
  rfl

/-! ### Exact Tracing Correctness -/

/-- Two tag curves agreeing at two distinct indices coincide in both base and slope. -/
public theorem eq_of_trsTagPoint_eq_two [Fact q.Prime] (hnq : n < q) {a0₁ a0₂ a1₁ a1₂ : G}
    {i j : Fin n} (hij : i ≠ j)
    (hi : trsTagPoint q a0₁ a1₁ i = trsTagPoint q a0₂ a1₂ i)
    (hj : trsTagPoint q a0₁ a1₁ j = trsTagPoint q a0₂ a1₂ j) :
    a0₁ = a0₂ ∧ a1₁ = a1₂ := by
  have hdiff : (trsPoint q i - trsPoint q j) • (a1₁ - a1₂) = 0 := by
    simp only [trsTagPoint] at hi hj
    rw [sub_smul, smul_sub, smul_sub]
    calc trsPoint q i • a1₁ - trsPoint q i • a1₂ - (trsPoint q j • a1₁ - trsPoint q j • a1₂)
        = (a0₁ + trsPoint q i • a1₁) - (a0₂ + trsPoint q i • a1₂) -
            ((a0₁ + trsPoint q j • a1₁) - (a0₂ + trsPoint q j • a1₂)) := by abel
      _ = 0 := by rw [hi, hj, sub_self, sub_self, sub_self]
  have hne : trsPoint q i - trsPoint q j ≠ 0 :=
    sub_ne_zero.mpr fun h => hij (trsPoint_injective hnq h)
  have ha1 : a1₁ = a1₂ := sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hne)
  have ha0 : a0₁ = a0₂ := by
    simp only [trsTagPoint, ha1] at hi
    exact add_right_cancel hi
  exact ⟨ha0, ha1⟩

/-- For `2 <= n < q` and prime `q`, having `(a0_1, a1_1) = (a0_2, a1_2)` is equivalent to having at
least two matching tag-curve indices (matching Fujisaki-Suzuki's `TList` criterion). -/
public theorem saltedTrsTrace_hits_ge_two_iff [Fact q.Prime] [DecidableEq G]
    (hn2 : 2 ≤ n) (hnq : n < q) (a0₁ a0₂ a1₁ a1₂ : G) :
    (a0₁ = a0₂ ∧ a1₁ = a1₂) ↔ 2 ≤ (trsTraceHits q n a0₁ a0₂ a1₁ a1₂).length := by
  constructor
  · rintro ⟨rfl, rfl⟩
    simpa only [trsTraceHits, decide_true, List.filter_true, List.length_finRange] using hn2
  · intro hlen
    match hm : trsTraceHits q n a0₁ a0₂ a1₁ a1₂ with
    | [] => simp [hm] at hlen
    | [_] => simp [hm] at hlen
    | i :: j :: _ =>
      have hnd : (trsTraceHits q n a0₁ a0₂ a1₁ a1₂).Nodup := (List.nodup_finRange n).filter _
      rw [hm, List.nodup_cons] at hnd
      have hij : i ≠ j := fun h => hnd.1 (h ▸ List.mem_cons_self)
      have hi : i ∈ trsTraceHits q n a0₁ a0₂ a1₁ a1₂ := hm ▸ List.mem_cons_self
      have hj : j ∈ trsTraceHits q n a0₁ a0₂ a1₁ a1₂ :=
        hm ▸ List.mem_cons_of_mem _ List.mem_cons_self
      simp only [trsTraceHits, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hi hj
      exact eq_of_trsTagPoint_eq_two hnq hij hi hj

/-- **Tracing correctness (same signer, same message).** Two honest signatures by the same signer
on the same message under the same issue tag always trace as `linked`. -/
public theorem saltedTrsTrace_sign_sign_same_msg [Fact q.Prime] [DecidableEq G] (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (π : Fin n) (sk : ZMod q)
    (c₁ c₂ : SaltedTRSSignCoins q n) :
    saltedTrsTrace H a tag m (saltedTrsSign g H a tag m π sk c₁)
      m (saltedTrsSign g H a tag m π sk c₂) = .linked := by
  simp [saltedTrsTrace, saltedTrsTraceOfBases, saltedTrsSign, trsFinishSig]

/-- **Tracing correctness (same signer, distinct messages).** Two honest signatures by the same
signer under the same issue tag trace as `accused (tag.ring pi)` whenever their message bases
differ (`H_2(a, tag, m_1) != H_2(a, tag, m_2)`). -/
public theorem saltedTrsTrace_sign_sign_diff_msg [Fact q.Prime] [DecidableEq G] (hnq : n < q)
    (g : G) (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m₁ m₂ : M) (π : Fin n) (sk : ZMod q)
    (c₁ c₂ : SaltedTRSSignCoins q n)
    (ha0 : trsMsgBase H a tag m₁ ≠ trsMsgBase H a tag m₂) :
    saltedTrsTrace H a tag m₁ (saltedTrsSign g H a tag m₁ π sk c₁)
      m₂ (saltedTrsSign g H a tag m₂ π sk c₂) = .accused (tag.ring π) := by
  simp only [saltedTrsTrace, saltedTrsTraceOfBases, saltedTrsSign, trsFinishSig, ha0, false_and,
    ↓reduceIte]
  set hits := trsTraceHits q n (trsMsgBase H a tag m₁) (trsMsgBase H a tag m₂)
    (trsSignSlope (trsTagBase H a tag) (trsMsgBase H a tag m₁) π sk)
    (trsSignSlope (trsTagBase H a tag) (trsMsgBase H a tag m₂) π sk)
  have hmem : π ∈ hits := by
    simp only [hits, trsTraceHits, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      trsTagPoint_signSlope_self hnq]
  have huniq : ∀ j ∈ hits, j = π := by
    intro j hj
    by_contra hne
    simp only [hits, trsTraceHits, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hj
    exact ha0 (eq_of_trsTagPoint_eq_two hnq hne hj (by simp [trsTagPoint_signSlope_self hnq])).1
  have hnd : hits.Nodup := (List.nodup_finRange n).filter _
  cases hlist : hits with
  | nil => simp [hlist] at hmem
  | cons x xs =>
    cases xs with
    | nil =>
      rw [hlist, List.mem_singleton] at hmem
      simp [hmem]
    | cons y _ =>
      rw [hlist, List.nodup_cons] at hnd
      have hx := huniq x (hlist ▸ List.mem_cons_self)
      have hy := huniq y (hlist ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      exact absurd (hx ▸ hy ▸ List.mem_cons_self) hnd.1

/-- **Tracing correctness (independent).** Two signatures whose tag-curve points are pointwise
distinct on a nonempty ring trace as `independent`. -/
public theorem saltedTrsTrace_sign_sign_diff_signer [DecidableEq G] [NeZero n]
    (tag : SaltedTRSTag Issue G n) (a0₁ a0₂ : G) (sig₁ sig₂ : SaltedTRSSig G q n)
    (hdisj : ∀ i : Fin n, trsTagPoint q a0₁ sig₁.a1 i ≠ trsTagPoint q a0₂ sig₂.a1 i) :
    saltedTrsTraceOfBases tag a0₁ a0₂ sig₁ sig₂ = .independent := by
  have hne : ¬ (a0₁ = a0₂ ∧ sig₁.a1 = sig₂.a1) := by
    rintro ⟨h0, h1⟩
    exact hdisj 0 (by rw [h0, h1])
  have hempty : trsTraceHits q n a0₁ a0₂ sig₁.a1 sig₂.a1 = [] :=
    List.filter_eq_nil_iff.mpr fun i _ => by simp [hdisj i]
  simp [saltedTrsTraceOfBases, hne, hempty]

/-- **Tracing correctness (distinct signers, same message).** Two honest signatures by distinct
signers on the same message trace as `independent` whenever their message base avoids the single
collinear slope value. -/
public theorem saltedTrsTrace_sign_sign_diff_signer_same_msg [Fact q.Prime] [DecidableEq G]
    (hnq : n < q) (g : G) (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) {π₁ π₂ : Fin n} (sk₁ sk₂ : ZMod q)
    (c₁ c₂ : SaltedTRSSignCoins q n)
    (hcol : (trsPoint q π₂ - trsPoint q π₁) • trsMsgBase H a tag m ≠
      trsPoint q π₂ • (sk₁ • trsTagBase H a tag) -
        trsPoint q π₁ • (sk₂ • trsTagBase H a tag)) :
    saltedTrsTrace H a tag m (saltedTrsSign g H a tag m π₁ sk₁ c₁)
      m (saltedTrsSign g H a tag m π₂ sk₂ c₂) = .independent := by
  have : NeZero n := ⟨Nat.ne_of_gt (Fin.pos π₁)⟩
  refine saltedTrsTrace_sign_sign_diff_signer tag _ _ _ _ fun i hi => hcol ?_
  simp only [saltedTrsSign, trsFinishSig, trsTagPoint, add_right_inj] at hi
  have hs : trsSignSlope (trsTagBase H a tag) (trsMsgBase H a tag m) π₁ sk₁ =
      trsSignSlope (trsTagBase H a tag) (trsMsgBase H a tag m) π₂ sk₂ :=
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub, hi, sub_self])).resolve_left
      (trsPoint_ne_zero hnq i))
  have hm := congrArg (fun x => (trsPoint q π₁ * trsPoint q π₂) • x) hs
  dsimp only [trsSignSlope] at hm
  rw [smul_smul, mul_assoc, mul_comm (trsPoint q π₂), ← mul_assoc,
    mul_inv_cancel₀ (trsPoint_ne_zero hnq π₁), one_mul,
    smul_smul, mul_assoc, mul_inv_cancel₀ (trsPoint_ne_zero hnq π₂), mul_one,
    smul_sub, smul_sub] at hm
  rw [sub_smul]
  calc trsPoint q π₂ • trsMsgBase H a tag m - trsPoint q π₁ • trsMsgBase H a tag m
      = (trsPoint q π₂ • (sk₁ • trsTagBase H a tag) - trsPoint q π₁ • (sk₂ • trsTagBase H a tag)) -
          ((trsPoint q π₂ • (sk₁ • trsTagBase H a tag) - trsPoint q π₂ • trsMsgBase H a tag m) -
            (trsPoint q π₁ • (sk₂ • trsTagBase H a tag) -
              trsPoint q π₁ • trsMsgBase H a tag m)) := by abel
    _ = _ := by rw [hm, sub_self, sub_zero]

/-! ### Binding, Special Soundness, Pigeonhole, and HVZK Bijection -/

/-- A slope `a1` is bound to ring index `i` with witness `x` when `ring i = x * g` and
`sigma i = x * h`. -/
@[expose] public def SaltedTRSBindsAt (g h a0 : G) (tag : SaltedTRSTag Issue G n) (a1 : G)
    (i : Fin n) (x : ZMod q) : Prop :=
  tag.ring i = x • g ∧ trsTagPoint q a0 a1 i = x • h

/-- A slope `a1` is bound to the issue tag when it is bound to at least one ring member. -/
@[expose] public def SaltedTRSBinds (q : ℕ) [Module (ZMod q) G] (g h a0 : G)
    (tag : SaltedTRSTag Issue G n) (a1 : G) : Prop :=
  ∃ (i : Fin n) (x : ZMod q), SaltedTRSBindsAt g h a0 tag a1 i x

/-- Honest signatures are bound to the signing index and secret key. -/
public theorem saltedTrsBinds_sign [Fact q.Prime] (hnq : n < q) (g h a0 : G)
    (tag : SaltedTRSTag Issue G n) {π : Fin n} {sk : ZMod q} (hπ : tag.ring π = sk • g) :
    SaltedTRSBindsAt g h a0 tag (trsSignSlope h a0 π sk) π sk :=
  ⟨hπ, trsTagPoint_signSlope_self hnq h a0 π sk⟩

/-- **2-special soundness** of the 1-out-of-`n` Chaum-Pedersen OR-proof: two valid responses for
the same commitment vectors `(u, v)` and distinct master challenge sums extract a binding index and
secret key. -/
public theorem saltedTrs_specialSoundness [Fact q.Prime] (g h a0 : G)
    (tag : SaltedTRSTag Issue G n) {a1 : G} {c₁ c₂ z₁ z₂ : Fin n → ZMod q}
    (hG : trsCommitG g tag ⟨a1, c₁, z₁⟩ = trsCommitG g tag ⟨a1, c₂, z₂⟩)
    (hH : trsCommitH h a0 ⟨a1, c₁, z₁⟩ = trsCommitH h a0 ⟨a1, c₂, z₂⟩)
    (hne : ∑ i : Fin n, c₁ i ≠ ∑ i : Fin n, c₂ i) :
    ∃ i : Fin n, c₁ i ≠ c₂ i ∧
      SaltedTRSBindsAt g h a0 tag a1 i ((z₁ i - z₂ i) * (c₂ i - c₁ i)⁻¹) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun heq : c₁ = c₂ => hne (by rw [heq]))
  have hcd : c₂ i - c₁ i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  have hg_i : (c₂ i - c₁ i) • tag.ring i = (z₁ i - z₂ i) • g := by
    have he := congrFun hG i
    simp only [trsCommitG] at he
    rw [sub_smul, sub_smul]
    calc c₂ i • tag.ring i - c₁ i • tag.ring i
        = (z₂ i • g + c₂ i • tag.ring i) - (z₁ i • g + c₁ i • tag.ring i) +
            (z₁ i • g - z₂ i • g) := by abel
      _ = _ := by rw [← he, sub_self, zero_add]
  have hh_i : (c₂ i - c₁ i) • trsTagPoint q a0 a1 i = (z₁ i - z₂ i) • h := by
    have he := congrFun hH i
    simp only [trsCommitH] at he
    rw [sub_smul, sub_smul]
    calc c₂ i • trsTagPoint q a0 a1 i - c₁ i • trsTagPoint q a0 a1 i
        = (z₂ i • h + c₂ i • trsTagPoint q a0 a1 i) -
            (z₁ i • h + c₁ i • trsTagPoint q a0 a1 i) +
            (z₁ i • h - z₂ i • h) := by abel
      _ = _ := by rw [← he, sub_self, zero_add]
  refine ⟨i, hi, ?_, ?_⟩
  · rw [mul_comm, mul_smul, ← hg_i, inv_smul_smul₀ hcd]
  · rw [mul_comm, mul_smul, ← hh_i, inv_smul_smul₀ hcd]

/-- **Unique bad challenge.** An unbound tuple `(tag, a1)` and commitment pair `(u, v)` admit at
most one master challenge `c : ZMod q` with a satisfying OR-proof response. -/
public theorem saltedTrs_unique_chal_of_not_binds [Fact q.Prime] (g h a0 : G)
    (tag : SaltedTRSTag Issue G n) (a1 : G) (u v : Fin n → G)
    (hub : ¬ SaltedTRSBinds q g h a0 tag a1) {r₁ r₂ : ZMod q}
    (h₁ : ∃ c z : Fin n → ZMod q, ∑ i, c i = r₁ ∧
      trsCommitG g tag ⟨a1, c, z⟩ = u ∧ trsCommitH h a0 ⟨a1, c, z⟩ = v)
    (h₂ : ∃ c z : Fin n → ZMod q, ∑ i, c i = r₂ ∧
      trsCommitG g tag ⟨a1, c, z⟩ = u ∧ trsCommitH h a0 ⟨a1, c, z⟩ = v) :
    r₁ = r₂ := by
  by_contra hne
  obtain ⟨c₁, z₁, hs₁, hg₁, hh₁⟩ := h₁
  obtain ⟨c₂, z₂, hs₂, hg₂, hh₂⟩ := h₂
  obtain ⟨i, -, hb⟩ := saltedTrs_specialSoundness g h a0 tag (hg₁.trans hg₂.symm)
    (hh₁.trans hh₂.symm) (by rwa [hs₁, hs₂])
  exact hub ⟨i, _, hb⟩

/-- Two signatures bound to the same ring index cannot trace as `independent` when `g != 0`. -/
public theorem saltedTrsTrace_ne_independent_of_binds_same [Fact q.Prime] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (h a0₁ a0₂ : G) (tag : SaltedTRSTag Issue G n)
    (sig₁ sig₂ : SaltedTRSSig G q n) {i : Fin n} {x₁ x₂ : ZMod q}
    (hb₁ : SaltedTRSBindsAt g h a0₁ tag sig₁.a1 i x₁)
    (hb₂ : SaltedTRSBindsAt g h a0₂ tag sig₂.a1 i x₂) :
    saltedTrsTraceOfBases tag a0₁ a0₂ sig₁ sig₂ ≠ .independent := by
  have hx : x₁ = x₂ := sub_eq_zero.mp <|
    (smul_eq_zero.mp (by rw [sub_smul, ← hb₁.1, ← hb₂.1, sub_self])).resolve_right hg
  have hmem : i ∈ trsTraceHits q n a0₁ a0₂ sig₁.a1 sig₂.a1 := by
    simp only [trsTraceHits, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      hb₁.2, hb₂.2, hx]
  unfold saltedTrsTraceOfBases
  split_ifs
  · simp
  · cases hl : trsTraceHits q n a0₁ a0₂ sig₁.a1 sig₂.a1 with
    | nil => simp [hl] at hmem
    | cons _ xs => cases xs <;> simp

/-- **Pigeonhole soundness.** Among `n + 1` pairwise `independent` signatures on an `n`-member ring
with `g != 0`, at least one signature is not bound to the tag. -/
public theorem exists_not_binds_of_pairwise_independent [Fact q.Prime] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (h : G) (tag : SaltedTRSTag Issue G n)
    (a0 : Fin (n + 1) → G) (sigs : Fin (n + 1) → SaltedTRSSig G q n)
    (hind : ∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ →
      saltedTrsTraceOfBases tag (a0 k₁) (a0 k₂) (sigs k₁) (sigs k₂) = .independent) :
    ∃ k : Fin (n + 1), ¬ SaltedTRSBinds q g h (a0 k) tag (sigs k).a1 := by
  by_contra hall
  push Not at hall
  choose idx hidx using (fun k => hall k)
  choose wit hwit using hidx
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx
    (by simp : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)))
  exact saltedTrsTrace_ne_independent_of_binds_same hg h (a0 k₁) (a0 k₂) tag (sigs k₁) (sigs k₂)
    (hwit k₁) (heq ▸ hwit k₂) (hind k₁ k₂ hne)

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Exact special-HVZK bijection identifying `(realCoins, challenge)` with
`(unusedC, unusedZ, simCoins)`. -/
@[expose] public def saltedTrsSimSignEquiv (π : Fin n) (sk : ZMod q) :
    SaltedTRSSignCoins q n × ZMod q ≃ ZMod q × ZMod q × SaltedTRSSimCoins q n where
  toFun p :=
    let coins := p.1
    let cπ := p.2 - ∑ i ∈ Finset.univ.erase π, coins.cOthers i
    (coins.cOthers π, coins.zOthers π,
      ⟨Function.update coins.cOthers π cπ,
        Function.update coins.zOthers π (coins.nonce - cπ * sk)⟩)
  invFun s :=
    let (c0, z0, sim) := s
    (⟨sim.resp π + sim.chal π * sk, Function.update sim.chal π c0,
      Function.update sim.resp π z0⟩, ∑ i : Fin n, sim.chal i)
  left_inv := fun ⟨⟨w, cO, zO⟩, c⟩ => by
    have hc : ∑ i : Fin n,
        Function.update cO π (c - ∑ j ∈ Finset.univ.erase π, cO j) i = c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π), Function.update_self,
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _,
        sub_add_cancel]
    refine Prod.ext (SaltedTRSSignCoins.ext ?_ ?_ ?_) hc
    · simp only [Function.update_self, sub_add_cancel]
    · funext i
      by_cases hi : i = π <;> simp [hi]
    · funext i
      by_cases hi : i = π <;> simp [hi]
  right_inv := fun ⟨c0, z0, ⟨ch, rp⟩⟩ => by
    have hsum : ∑ i ∈ Finset.univ.erase π, Function.update ch π c0 i =
        ∑ i ∈ Finset.univ.erase π, ch i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    have hcπ : (∑ i : Fin n, ch i) - ∑ i ∈ Finset.univ.erase π, Function.update ch π c0 i =
        ch π := by
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ π), add_sub_cancel_right]
    refine Prod.ext (by simp) (Prod.ext (by simp) (SaltedTRSSimCoins.ext ?_ ?_))
    · dsimp only
      rw [hcπ]
      funext i
      by_cases hi : i = π <;> simp [hi]
    · dsimp only
      rw [hcπ]
      funext i
      by_cases hi : i = π <;> simp [hi]

/-- If `saltedTrsTraceOfBases tag a0_1 a0_2 sig_1 sig_2 = accused pkStar` on an injective ring with
`tag.ring iStar = pkStar`, then `a0_1 != a0_2` and `sigma_1 iStar = sigma_2 iStar`. -/
public theorem eq_of_trace_accused [Fact q.Prime] [DecidableEq G] (hnq : n < q)
    {tag : SaltedTRSTag Issue G n} (hinj : Function.Injective tag.ring) {iStar : Fin n}
    {pkStar a0₁ a0₂ : G} (hpk : tag.ring iStar = pkStar) {sig₁ sig₂ : SaltedTRSSig G q n}
    (ht : saltedTrsTraceOfBases tag a0₁ a0₂ sig₁ sig₂ = .accused pkStar) :
    a0₁ ≠ a0₂ ∧ trsTagPoint q a0₁ sig₁.a1 iStar = trsTagPoint q a0₂ sig₂.a1 iStar := by
  unfold saltedTrsTraceOfBases at ht
  by_cases hboth : a0₁ = a0₂ ∧ sig₁.a1 = sig₂.a1
  · simp [hboth] at ht
  · rw [ite_eq_right hboth] at ht
    cases hl : trsTraceHits q n a0₁ a0₂ sig₁.a1 sig₂.a1 with
    | nil => simp [hl] at ht
    | cons i xs =>
      cases xs with
      | nil =>
        rw [hl] at ht
        injection ht with hring
        have hi_eq : i = iStar := hinj (hring.trans hpk.symm)
        have hmem : iStar ∈ trsTraceHits q n a0₁ a0₂ sig₁.a1 sig₂.a1 :=
          hl ▸ hi_eq ▸ List.mem_cons_self
        simp only [trsTraceHits, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hmem
        refine ⟨fun ha0 => hboth ⟨ha0, ?_⟩, hmem⟩
        have hsub : trsPoint q iStar • (sig₁.a1 - sig₂.a1) = 0 := by
          rw [trsTagPoint, trsTagPoint, ha0, add_right_inj] at hmem
          rw [smul_sub, hmem, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (trsPoint_ne_zero hnq iStar))
      | cons _ _ => simp [hl] at ht

end GroupAlgebra

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
