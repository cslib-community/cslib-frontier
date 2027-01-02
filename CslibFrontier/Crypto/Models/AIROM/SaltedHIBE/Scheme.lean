/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.Sigma
import CslibFrontier.Probability.PMF.UniformPi

/-!
# Salted Random-Oracle Hierarchical Identity-Based Encryption: Scheme and Correctness

Formalizes the Gentry-Silverberg pairing-based depth-`L` Hierarchical Identity-Based Encryption
(`SaltedHIBE`) scheme over an asymmetric (or symmetric) bilinear pairing
`pair : G1 ->_l[F] G2 ->_l[F] Gt` with salted random oracles:

* Per-level identity hash `H1 : Salt x (Fin (L + 1) x Id) -> G2`, embedded in the first coordinate
  of the unified salted oracle `H : SaltedHibeDomain L Salt Id Gt -> G2 x BitString mLen` on the
  `Sum.inl` branch.
* Pairing-output mask `H2 : Salt x Gt -> BitString mLen`, embedded in the second coordinate of `H`
  on the `Sum.inr` branch.

Hierarchies support depths `0 .. L`: an identity `id : HibeId L Id` consists of a level-0 root
component `id.root : Id` and a delegation path `id.path : List Id` of length `<= L` (depth `0`
recovers Boneh-Franklin `BasicIdent`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeDomain`,
  `Cslib.Crypto.AIROM.SaltedHIBE.SaltedHibeRange`: unified domain-separated salted RO types.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeHash1`, `Cslib.Crypto.AIROM.SaltedHIBE.hibeHash2`:
  projections to `H1` and `H2`.
* `Cslib.Crypto.AIROM.SaltedHIBE.HibeId`, `HibeId.extend`, `HibeId.extendList`, `HibeId.IsPrefix`,
  `HibeId.isPrefixOf`, `HibeId.firstDiverge`: depth-`0 .. L` hierarchical identities and prefix
  relations.
* `Cslib.Crypto.AIROM.SaltedHIBE.HibeSK`, `Cslib.Crypto.AIROM.SaltedHIBE.HibeCT`: secret keys and
  ciphertexts.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeExtract`, `Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegate`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegateChain`, `Cslib.Crypto.AIROM.SaltedHIBE.hibeEncrypt`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeDecrypt`: deterministic core algorithms.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeExtractComp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegateComp`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegateChainComp`: randomized key extraction and delegation.

## Main results

* `Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegate_extract`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeDelegateChain_extract`: delegated keys match root-extracted
  keys algebraically across depths `0 .. L`.
* `Cslib.Crypto.AIROM.SaltedHIBE.hibeDecrypt_encrypt`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeDecrypt_delegate_encrypt`,
  `Cslib.Crypto.AIROM.SaltedHIBE.hibeDecrypt_delegateChain_encrypt`: exact decryption correctness
  for root-extracted and arbitrarily delegated keys across depths `0 .. L`.
* `Cslib.Crypto.AIROM.SaltedHIBE.eval_hibeDelegateComp_extract_eq`,
  `Cslib.Crypto.AIROM.SaltedHIBE.eval_hibeDelegateChainComp_extract_eq`: exact `PMF` equality
  between delegated keys and fresh root-extracted keys.
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability
open scoped Probability

/-! ### Unified Domain-Separated Salted Random Oracle Types -/

/-- Unified domain-separated salted random oracle domain: `Sum.inl (lvl, id)` queries the
per-level identity hash `H1` and `Sum.inr gt` queries the pairing-output mask `H2`. -/
public abbrev SaltedHibeDomain (L : ℕ) (Salt Id Gₜ : Type) : Type :=
  Salt × ((Fin (L + 1) × Id) ⊕ Gₜ)

/-- Unified salted random oracle output type carrying `G2` (for `H1`) and `BitString mLen`
(for `H2`). -/
public abbrev SaltedHibeRange (G₂ : Type) (mLen : ℕ) : Type :=
  G₂ × BitString mLen

/-- Per-level identity hash `H1(a, (lvl, id)) : G2` extracted from the unified salted oracle. -/
@[expose] public def hibeHash1 {L : ℕ} {Salt Id G₂ Gₜ : Type} {mLen : ℕ}
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (q : Salt × (Fin (L + 1) × Id)) : G₂ :=
  (H (q.1, Sum.inl q.2)).1

/-- Pairing-output mask `H2(a, gt) : BitString mLen` extracted from the unified salted oracle. -/
@[expose] public def hibeHash2 {L : ℕ} {Salt Id G₂ Gₜ : Type} {mLen : ℕ}
    (H : SaltedHibeDomain L Salt Id Gₜ → SaltedHibeRange G₂ mLen)
    (q : Salt × Gₜ) : BitString mLen :=
  (H (q.1, Sum.inr q.2)).2

/-! ### Depth-`0 .. L` Hierarchical Identities -/

/-- A hierarchical identity of depth `0 .. L`: level-0 root identity `root` and delegation path
`path` of length at most `L` (depth `0` corresponds to `path = []`). -/
@[ext] public structure HibeId (L : ℕ) (Id : Type) where
  /-- Level-0 root identity component. -/
  root : Id
  /-- Lower-level delegation components of length `0 .. L`. -/
  path : List Id
  /-- Depth bound `path.length <= L`. -/
  depth_le : path.length ≤ L
  deriving DecidableEq

namespace HibeId

/-- Depth-0 (root-level) hierarchical identity with empty delegation path. -/
@[expose] public def ofRoot (L : ℕ) {Id : Type} (root : Id) : HibeId L Id :=
  ⟨root, [], Nat.zero_le L⟩

/-- Extend a hierarchical identity by one child component at level `id.path.length + 1`. -/
@[expose] public def extend {L : ℕ} {Id : Type} (id : HibeId L Id) (next : Id)
    (hlt : id.path.length < L) : HibeId L Id :=
  ⟨id.root, id.path ++ [next], by simp only [List.length_append, List.length_singleton]; omega⟩

/-- Length of an extended identity path increases by `1`. -/
@[simp] public theorem length_extend {L : ℕ} {Id : Type} (id : HibeId L Id) (next : Id)
    (hlt : id.path.length < L) :
    (id.extend next hlt).path.length = id.path.length + 1 := by
  simp [extend]

/-- Extend a hierarchical identity by a list of child components. -/
@[expose] public def extendList {L : ℕ} {Id : Type} (id : HibeId L Id) (suf : List Id)
    (hlen : id.path.length + suf.length ≤ L) : HibeId L Id :=
  ⟨id.root, id.path ++ suf, by simpa only [List.length_append] using hlen⟩

/-- Ancestor/prefix relation: `anc` is a prefix of `desc` iff they share the same level-0 root and
`anc.path` is a list prefix of `desc.path`. -/
@[expose] public def IsPrefix {L : ℕ} {Id : Type} (anc desc : HibeId L Id) : Prop :=
  anc.root = desc.root ∧ anc.path <+: desc.path

/-- Boolean decision procedure for `HibeId.IsPrefix`. -/
@[expose] public def isPrefixOf {L : ℕ} {Id : Type} [DecidableEq Id]
    (anc desc : HibeId L Id) : Bool :=
  decide (anc.root = desc.root ∧ anc.path <+: desc.path)

/-- `isPrefixOf` decides `IsPrefix`. -/
@[simp] public theorem isPrefixOf_eq_true_iff {L : ℕ} {Id : Type} [DecidableEq Id]
    (anc desc : HibeId L Id) :
    anc.isPrefixOf desc = true ↔ anc.IsPrefix desc := by
  simp [isPrefixOf, IsPrefix]

/-- Every hierarchical identity is a prefix of itself. -/
@[simp] public theorem isPrefix_refl {L : ℕ} {Id : Type} (id : HibeId L Id) :
    id.IsPrefix id :=
  ⟨rfl, List.prefix_refl _⟩

/-- First delegation index where `cand` diverges from `target` (either beyond `target.path.length`
or differing in component). -/
@[expose] public def firstDiverge {L : ℕ} {Id : Type} [DecidableEq Id]
    (target cand : HibeId L Id) : Option (Fin cand.path.length) :=
  (List.finRange cand.path.length).find? fun j =>
    decide (target.path[j.val]? ≠ some cand.path[j.val])

/-- Any index returned by `firstDiverge target cand` lies off `target`'s delegation path. -/
public theorem firstDiverge_spec {L : ℕ} {Id : Type} [DecidableEq Id]
    {target cand : HibeId L Id} {j : Fin cand.path.length}
    (h : firstDiverge target cand = some j) :
    target.path[j.val]? ≠ some cand.path[j.val] := by
  unfold firstDiverge at h
  have hp := List.find?_some h
  exact of_decide_eq_true hp

/-- Whenever `cand` shares `target.root` and is not a prefix of `target`, `firstDiverge` finds a
valid diverging index `j : Fin cand.path.length`. -/
public theorem firstDiverge_isSome_of_not_isPrefix {L : ℕ} {Id : Type} [DecidableEq Id]
    {target cand : HibeId L Id} (hroot : cand.root = target.root)
    (hnot : ¬ cand.IsPrefix target) :
    ∃ j : Fin cand.path.length,
      firstDiverge target cand = some j ∧ target.path[j.val]? ≠ some cand.path[j.val] := by
  cases hf : firstDiverge target cand with
  | some j => exact ⟨j, rfl, firstDiverge_spec hf⟩
  | none =>
    exfalso
    have hall : ∀ j : Fin cand.path.length, target.path[j.val]? = some cand.path[j.val] := by
      intro j
      have hnone := List.find?_eq_none.mp hf j (List.mem_finRange j)
      simpa only [decide_eq_true_eq, not_not] using hnone
    have hlen : cand.path.length ≤ target.path.length := by
      by_contra hlt
      push Not at hlt
      have h0 := hall ⟨target.path.length, hlt⟩
      rw [List.getElem?_eq_none le_rfl] at h0
      cases h0
    have htake : cand.path = target.path.take cand.path.length := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
      have hi' : i < target.path.length := lt_of_lt_of_le hi hlen
      have h0 := hall ⟨i, hi⟩
      rw [List.getElem?_eq_getElem hi'] at h0
      simp only [Option.some.injEq] at h0
      simp [List.getElem_take, h0]
    exact hnot ⟨hroot, htake ▸ List.take_prefix cand.path.length target.path⟩

/-- Equivalence between `HibeId L Id` and `Id x (Sigma k : Fin (L + 1), Fin k.val -> Id)`. -/
@[expose] public def equivSigma (L : ℕ) (Id : Type) :
    HibeId L Id ≃ Id × Σ k : Fin (L + 1), (Fin k.val → Id) where
  toFun id := (id.root, ⟨⟨id.path.length, Nat.lt_succ_of_le id.depth_le⟩, fun j => id.path[j]⟩)
  invFun
    | (r, ⟨k, f⟩) => ⟨r, List.ofFn f, by
        simpa only [List.length_ofFn] using Nat.le_of_lt_succ k.isLt⟩
  left_inv id := by
    apply HibeId.ext
    · rfl
    · simp
  right_inv
    | (r, ⟨k, f⟩) => by
      dsimp only
      refine Prod.ext rfl (Sigma.ext (Fin.ext (by simp)) ?_)
      refine Function.hfunext (by simp) fun i j hij => ?_
      have hval : i.val = j.val := (Fin.heq_ext_iff (by simp)).mp hij
      exact heq_of_eq (by simp [hval])

public instance instFintype (L : ℕ) (Id : Type) [Fintype Id] : Fintype (HibeId L Id) :=
  Fintype.ofEquiv _ (equivSigma L Id).symm

public instance instNonempty (L : ℕ) (Id : Type) [Nonempty Id] : Nonempty (HibeId L Id) :=
  ⟨ofRoot L (Classical.arbitrary Id)⟩

end HibeId

/-! ### Secret Keys, Ciphertexts, and Deterministic Algorithms -/

/-- A Gentry-Silverberg HIBE secret key at depth `k`: combined identity key element `key : G2` and
delegation randomness commitments `comms : List G1` of length `k`. -/
@[ext] public structure HibeSK (G₁ G₂ : Type) where
  /-- Combined secret key point `msk * P0 + sum_{j < k} t_j * P_{j+1}` in `G2`. -/
  key : G₂
  /-- Delegation randomness commitments `[t_0 * g1, ..., t_{k-1} * g1]` in `G1`. -/
  comms : List G₁
  deriving DecidableEq

/-- A Gentry-Silverberg HIBE ciphertext at depth `k`: ephemeral base `u0 : G1`, per-level
ephemeral points `us : List G2` of length `k`, and masked message `v : BitString mLen`. -/
@[ext] public structure HibeCT (G₁ G₂ : Type) (mLen : ℕ) where
  /-- Ephemeral base element `r * g1` in `G1`. -/
  u0 : G₁
  /-- Per-level ephemeral elements `[r * P1, ..., r * P_k]` in `G2`. -/
  us : List G₂
  /-- Masked message `m + H2(a, r * pair mpk P0)`. -/
  v : BitString mLen
  deriving DecidableEq

/-- Level-0 identity hash point `H1(a, (0, id.root))` in `G2`. -/
@[expose] public def hibeRootPoint {L : ℕ} {G₂ Salt Id : Type}
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (a : Salt) (id : HibeId L Id) : G₂ :=
  H₁ (a, (⟨0, Nat.zero_lt_succ L⟩, id.root))

/-- Level-`(j + 1)` identity hash point `H1(a, (j + 1, id.path[j]))` in `G2`. -/
@[expose] public def hibeExtPoint {L : ℕ} {G₂ Salt Id : Type}
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (a : Salt) (id : HibeId L Id)
    (j : Fin id.path.length) : G₂ :=
  H₁ (a, (⟨j.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le j.isLt id.depth_le)⟩, id.path[j]))

/-- Appended scalar vector for single-step delegation from length `n` to length `m = n + 1`. -/
@[expose] public def snocScalar {α : Type} {n m : ℕ} (ts : Fin n → α) (t : α) : Fin m → α :=
  fun j => if hj : j.val < n then ts ⟨j.val, hj⟩ else t

private def snocScalarEquiv {α : Type} {n m : ℕ} (h : m = n + 1) :
    (Fin n → α) × α ≃ (Fin m → α) where
  toFun p := snocScalar p.1 p.2
  invFun f := (fun j => f ⟨j.val, by omega⟩, f ⟨n, by omega⟩)
  left_inv p := by
    apply Prod.ext
    · funext j
      simp [snocScalar, j.isLt]
    · simp [snocScalar]
  right_inv f := by
    funext j
    simp only [snocScalar]
    by_cases hj : j.val < n
    · simp [hj]
    · have hjlt := j.isLt
      have hjeq : j = ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
      simp [hjeq]

section SchemeCore

variable {L mLen : ℕ} {F G₁ G₂ Gₜ Salt Id : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Root secret-key extraction for `id` with master secret `msk` and per-level delegation scalars
`ts : Fin id.path.length -> F`. -/
@[expose] public def hibeExtract (g₁ : G₁) (H₁ : Salt × (Fin (L + 1) × Id) → G₂)
    (a : Salt) (msk : F) (id : HibeId L Id) (ts : Fin id.path.length → F) : HibeSK G₁ G₂ where
  key := msk • hibeRootPoint H₁ a id + ∑ j : Fin id.path.length, ts j • hibeExtPoint H₁ a id j
  comms := List.ofFn fun j => ts j • g₁

/-- Single-step public key delegation from `id` to `id.extend next hlt` using fresh scalar `t`. -/
@[expose] public def hibeDelegate (g₁ : G₁) (H₁ : Salt × (Fin (L + 1) × Id) → G₂)
    (a : Salt) (id : HibeId L Id) (hlt : id.path.length < L)
    (sk : HibeSK G₁ G₂) (next : Id) (t : F) : HibeSK G₁ G₂ where
  key := sk.key + t • H₁ (a, (⟨id.path.length + 1, Nat.succ_lt_succ hlt⟩, next))
  comms := sk.comms ++ [t • g₁]

/-- Iterated public key delegation along a list of `(childId, scalar)` pairs. -/
@[expose] public def hibeDelegateChain (g₁ : G₁) (H₁ : Salt × (Fin (L + 1) × Id) → G₂)
    (a : Salt) :
    (id : HibeId L Id) → (steps : List (Id × F)) → (id.path.length + steps.length ≤ L) →
    HibeSK G₁ G₂ → HibeSK G₁ G₂
  | _, [], _, sk => sk
  | id, (next, t) :: rest, hlen, sk =>
    have hlt : id.path.length < L := by simp only [List.length_cons] at hlen; omega
    have hrest : (id.extend next hlt).path.length + rest.length ≤ L := by
      rw [HibeId.length_extend]
      simp only [List.length_cons] at hlen
      omega
    hibeDelegateChain g₁ H₁ a (id.extend next hlt) rest hrest
      (hibeDelegate g₁ H₁ a id hlt sk next t)

/-- Salted Gentry-Silverberg HIBE encryption under `(a, mpk = msk * g1)` to `id` with randomness
`r : F` and message `m : BitString mLen`. -/
@[expose] public def hibeEncrypt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (H₂ : Salt × Gₜ → BitString mLen)
    (a : Salt) (mpk : G₁) (id : HibeId L Id) (r : F) (m : BitString mLen) :
    HibeCT G₁ G₂ mLen where
  u0 := r • g₁
  us := List.ofFn fun j => r • hibeExtPoint H₁ a id j
  v := m + H₂ (a, r • pair mpk (hibeRootPoint H₁ a id))

/-- Salted Gentry-Silverberg HIBE decryption using secret key `sk` and salt `a`. -/
@[expose] public def hibeDecrypt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (H₂ : Salt × Gₜ → BitString mLen) (a : Salt)
    (sk : HibeSK G₁ G₂) (ct : HibeCT G₁ G₂ mLen) : BitString mLen :=
  ct.v + H₂ (a, pair ct.u0 sk.key - (List.zipWith (fun q u => pair q u) sk.comms ct.us).sum)

/-- Single-step delegation of a root-extracted key equals root extraction for the extended
identity with appended scalar `snocScalar`. -/
public theorem hibeDelegate_extract (g₁ : G₁) (H₁ : Salt × (Fin (L + 1) × Id) → G₂)
    (a : Salt) (msk : F) (id : HibeId L Id) (hlt : id.path.length < L)
    (ts : Fin id.path.length → F) (next : Id) (t : F) :
    hibeDelegate g₁ H₁ a id hlt (hibeExtract g₁ H₁ a msk id ts) next t =
      hibeExtract g₁ H₁ a msk (id.extend next hlt) (snocScalar ts t) := by
  have hlen : (id.extend next hlt).path.length = id.path.length + 1 := id.length_extend next hlt
  apply HibeSK.ext
  · simp only [hibeDelegate, hibeExtract, add_assoc]
    have hroot : hibeRootPoint H₁ a (id.extend next hlt) = hibeRootPoint H₁ a id := rfl
    rw [hroot]
    congr 1
    rw [← Equiv.sum_comp (finCongr hlen).symm, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : snocScalar ts t ((finCongr hlen).symm j.castSucc) = ts j := by
        simp [snocScalar, j.isLt]
      have h2 : hibeExtPoint H₁ a (id.extend next hlt) ((finCongr hlen).symm j.castSucc) =
          hibeExtPoint H₁ a id j := by
        refine congrArg (fun p => H₁ (a, p)) (Prod.ext (Fin.ext (by simp)) ?_)
        change (id.path ++ [next])[j.val] = id.path[j.val]
        exact List.getElem_append_left j.isLt
      rw [h1, h2]
    · have h1 : snocScalar ts t ((finCongr hlen).symm (Fin.last id.path.length)) = t := by
        simp [snocScalar]
      have h2 : hibeExtPoint H₁ a (id.extend next hlt)
            ((finCongr hlen).symm (Fin.last id.path.length)) =
          H₁ (a, (⟨id.path.length + 1, Nat.succ_lt_succ hlt⟩, next)) := by
        refine congrArg (fun p => H₁ (a, p)) (Prod.ext (Fin.ext (by simp)) ?_)
        change (id.path ++ [next])[id.path.length] = next
        simp
      rw [h1, h2]
  · refine List.ext_getElem (by simp [hibeDelegate, hibeExtract, hlen]) fun i hi _ => ?_
    simp only [hibeDelegate, hibeExtract, List.getElem_ofFn, snocScalar]
    by_cases hlt' : i < id.path.length
    · rw [List.getElem_append_left (by simp [hlt']), List.getElem_ofFn]
      simp [hlt']
    · have hiEq : i = id.path.length := by simp [hibeDelegate, hibeExtract] at hi; omega
      subst hiEq
      simp

private theorem hibeExtract_eq_of_eq (g₁ : G₁) (H₁ : Salt × (Fin (L + 1) × Id) → G₂)
    (a : Salt) (msk : F) {id₁ id₂ : HibeId L Id} (hid : id₁ = id₂)
    (ts : Fin id₁.path.length → F) :
    hibeExtract g₁ H₁ a msk id₁ ts =
      hibeExtract g₁ H₁ a msk id₂
        (fun j => ts (j.cast (congrArg (fun x => x.path.length) hid.symm))) := by
  subst hid
  rfl

/-- Iterated delegation of a root-extracted key along any valid chain `steps` equals a
root-extracted key for `id.extendList (steps.map Prod.fst) hlen`. -/
public theorem hibeDelegateChain_extract (g₁ : G₁) (H₁ : Salt × (Fin (L + 1) × Id) → G₂)
    (a : Salt) (msk : F) :
    ∀ (id : HibeId L Id) (steps : List (Id × F)) (hlen : id.path.length + steps.length ≤ L)
      (ts : Fin id.path.length → F),
      ∃ ts' : Fin (id.extendList (steps.map Prod.fst) (by simpa using hlen)).path.length → F,
        hibeDelegateChain g₁ H₁ a id steps hlen (hibeExtract g₁ H₁ a msk id ts) =
          hibeExtract g₁ H₁ a msk (id.extendList (steps.map Prod.fst) (by simpa using hlen)) ts'
  | id, [], hlen, ts => by
    have hid : id = id.extendList (([] : List (Id × F)).map Prod.fst) (by simpa using hlen) := by
      apply HibeId.ext <;> simp [HibeId.extendList]
    exact ⟨_, hibeExtract_eq_of_eq g₁ H₁ a msk hid ts⟩
  | id, (next, t) :: rest, hlen, ts => by
    have hlt : id.path.length < L := by simp only [List.length_cons] at hlen; omega
    have hrest : (id.extend next hlt).path.length + rest.length ≤ L := by
      rw [HibeId.length_extend]
      simp only [List.length_cons] at hlen
      omega
    dsimp only [hibeDelegateChain]
    rw [hibeDelegate_extract]
    obtain ⟨ts', hts'⟩ := hibeDelegateChain_extract g₁ H₁ a msk (id.extend next hlt) rest hrest
      (snocScalar ts t)
    have hid : (id.extend next hlt).extendList (rest.map Prod.fst) (by simpa using hrest) =
        id.extendList (((next, t) :: rest).map Prod.fst) (by simpa using hlen) := by
      apply HibeId.ext <;> simp [HibeId.extend, HibeId.extendList]
    exact ⟨_, hts'.trans (hibeExtract_eq_of_eq g₁ H₁ a msk hid ts')⟩

/-- Summing a `List.zipWith` of two `List.ofFn` vectors is the `Finset` sum of the pointwise
combination. Shared by decryption correctness and the trapdoor-free key simulation. -/
public theorem sum_zipWith_ofFn {α β γ : Type*} [AddCommMonoid γ] {n : ℕ} (op : α → β → γ)
    (f : Fin n → α) (g : Fin n → β) :
    (List.zipWith op (List.ofFn f) (List.ofFn g)).sum = ∑ j : Fin n, op (f j) (g j) := by
  have hzip : List.zipWith op (List.ofFn f) (List.ofFn g) = List.ofFn fun j => op (f j) (g j) :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hzip, List.sum_ofFn]

/-- **Exact Decryption Correctness across Depths `0 .. L`.** Any root-extracted key for `id`
decrypts ciphertexts encrypted to `(a, msk * g1, id)` back to `m`. -/
@[simp] public theorem hibeDecrypt_encrypt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (H₂ : Salt × Gₜ → BitString mLen)
    (a : Salt) (msk : F) (id : HibeId L Id) (ts : Fin id.path.length → F)
    (r : F) (m : BitString mLen) :
    hibeDecrypt pair H₂ a (hibeExtract g₁ H₁ a msk id ts)
      (hibeEncrypt pair g₁ H₁ H₂ a (msk • g₁) id r m) = m := by
  unfold hibeDecrypt hibeEncrypt hibeExtract
  dsimp only
  rw [sum_zipWith_ofFn, map_add, map_sum]
  have hsum : ∑ j : Fin id.path.length, pair (r • g₁) (ts j • hibeExtPoint H₁ a id j) =
      ∑ j : Fin id.path.length, pair (ts j • g₁) (r • hibeExtPoint H₁ a id j) :=
    Finset.sum_congr rfl fun j _ => by
      simp only [map_smul, LinearMap.smul_apply]
      exact smul_comm _ _ _
  rw [hsum, add_sub_cancel_right, map_smul, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_comm]
  exact BitString.add_cancel_right m _

/-- **Single-Step Delegation Decryption Correctness.** A key delegated from `id` to
`id.extend next hlt` decrypts identically to a root-extracted key. -/
public theorem hibeDecrypt_delegate_encrypt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (H₂ : Salt × Gₜ → BitString mLen)
    (a : Salt) (msk : F) (id : HibeId L Id) (hlt : id.path.length < L)
    (ts : Fin id.path.length → F) (next : Id) (t r : F) (m : BitString mLen) :
    hibeDecrypt pair H₂ a
      (hibeDelegate g₁ H₁ a id hlt (hibeExtract g₁ H₁ a msk id ts) next t)
      (hibeEncrypt pair g₁ H₁ H₂ a (msk • g₁) (id.extend next hlt) r m) = m := by
  rw [hibeDelegate_extract, hibeDecrypt_encrypt]

/-- **Multi-Hop Delegation Decryption Correctness across Depths `0 .. L`.** Any key obtained by
delegating from `id` along `steps` decrypts ciphertexts for `id.extendList` identically to a
root-extracted key. -/
public theorem hibeDecrypt_delegateChain_encrypt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (H₂ : Salt × Gₜ → BitString mLen)
    (a : Salt) (msk : F) (id : HibeId L Id) (steps : List (Id × F))
    (hlen : id.path.length + steps.length ≤ L) (ts : Fin id.path.length → F)
    (r : F) (m : BitString mLen) :
    hibeDecrypt pair H₂ a
      (hibeDelegateChain g₁ H₁ a id steps hlen (hibeExtract g₁ H₁ a msk id ts))
      (hibeEncrypt pair g₁ H₁ H₂ a (msk • g₁)
        (id.extendList (steps.map Prod.fst) (by simpa using hlen)) r m) = m := by
  obtain ⟨ts', hts'⟩ := hibeDelegateChain_extract g₁ H₁ a msk id steps hlen ts
  rw [hts', hibeDecrypt_encrypt]

/-! ### Randomized Extraction and Delegation Distributional Equivalence -/

section Probabilistic

variable [Fintype F]

/-- Randomized root secret-key extraction sampling uniform delegation scalars in `F`. -/
@[expose] public noncomputable def hibeExtractComp (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (a : Salt) (msk : F) (id : HibeId L Id) :
    ProbComp (HibeSK G₁ G₂) := do
  let ts ← $ᵗ (Fin id.path.length → F)
  pure (hibeExtract g₁ H₁ a msk id ts)

/-- Randomized single-step public key delegation sampling a fresh uniform scalar in `F`. -/
@[expose] public noncomputable def hibeDelegateComp (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (a : Salt) (id : HibeId L Id)
    (hlt : id.path.length < L) (sk : HibeSK G₁ G₂) (next : Id) : ProbComp (HibeSK G₁ G₂) := do
  let t ← $ᵗ F
  pure (hibeDelegate g₁ H₁ a id hlt sk next t)

/-- Randomized iterated public key delegation along a suffix `suf : List Id`. -/
@[expose] public noncomputable def hibeDelegateChainComp (F : Type) [Field F] [Fintype F]
    [Module F G₁] [Module F G₂] (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (a : Salt) :
    (id : HibeId L Id) → (suf : List Id) → (id.path.length + suf.length ≤ L) →
    HibeSK G₁ G₂ → ProbComp (HibeSK G₁ G₂)
  | _, [], _, sk => pure sk
  | id, next :: rest, hlen, sk => do
    have hlt : id.path.length < L := by simp only [List.length_cons] at hlen; omega
    have hrest : (id.extend next hlt).path.length + rest.length ≤ L := by
      rw [HibeId.length_extend]
      simp only [List.length_cons] at hlen
      omega
    let sk' ← hibeDelegateComp (F := F) g₁ H₁ a id hlt sk next
    hibeDelegateChainComp F g₁ H₁ a (id.extend next hlt) rest hrest sk'

/-- **Single-Step Delegation Indistinguishability.** Extracting a key for `id` and running
`hibeDelegateComp` produces the exact same distribution as root-extracting for
`id.extend next hlt`. -/
public theorem eval_hibeDelegateComp_extract_eq (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (a : Salt) (msk : F)
    (id : HibeId L Id) (hlt : id.path.length < L) (next : Id) :
    ProbComp.eval (hibeExtractComp g₁ H₁ a msk id >>=
        fun sk => hibeDelegateComp (F := F) g₁ H₁ a id hlt sk next) =
      ProbComp.eval (hibeExtractComp g₁ H₁ a msk (id.extend next hlt)) := by
  have hlen : (id.extend next hlt).path.length = id.path.length + 1 := id.length_extend next hlt
  simp only [hibeExtractComp, hibeDelegateComp, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, hibeDelegate_extract]
  rw [← Probability.PMF.bind_uniformOfFintype_comp_prod
    (Probability.PMF.uniformOfFintype_map_equiv (snocScalarEquiv (α := F) hlen).symm)
    (fun ts t => PMF.pure (hibeExtract g₁ H₁ a msk (id.extend next hlt) (snocScalar ts t)))]
  refine congrArg (PMF.bind _) (funext fun ts' => ?_)
  have heq : snocScalar ((snocScalarEquiv (α := F) hlen).symm ts').1
      ((snocScalarEquiv (α := F) hlen).symm ts').2 = ts' :=
    (snocScalarEquiv (α := F) hlen).apply_symm_apply ts'
  rw [heq]

/-- **Multi-Hop Delegation Indistinguishability across Depths `0 .. L`.** Root-extracting for
`id` and delegating along any valid suffix `suf` yields the exact same `PMF` as direct root
extraction for `id.extendList suf hlen`. -/
public theorem eval_hibeDelegateChainComp_extract_eq (g₁ : G₁)
    (H₁ : Salt × (Fin (L + 1) × Id) → G₂) (a : Salt) (msk : F) :
    ∀ (id : HibeId L Id) (suf : List Id) (hlen : id.path.length + suf.length ≤ L),
      ProbComp.eval (hibeExtractComp g₁ H₁ a msk id >>=
          hibeDelegateChainComp F g₁ H₁ a id suf hlen) =
        ProbComp.eval (hibeExtractComp g₁ H₁ a msk (id.extendList suf hlen))
  | id, [], hlen => by
    have hid : id.extendList [] hlen = id := by apply HibeId.ext <;> simp [HibeId.extendList]
    rw [hid]
    simp [hibeDelegateChainComp]
  | id, next :: rest, hlen => by
    have hlt : id.path.length < L := by simp only [List.length_cons] at hlen; omega
    have hrest : (id.extend next hlt).path.length + rest.length ≤ L := by
      rw [HibeId.length_extend]
      simp only [List.length_cons] at hlen
      omega
    have hid : (id.extend next hlt).extendList rest hrest = id.extendList (next :: rest) hlen := by
      apply HibeId.ext <;> simp [HibeId.extend, HibeId.extendList]
    dsimp only [hibeDelegateChainComp]
    rw [← bind_assoc, ProbComp.eval_bind, eval_hibeDelegateComp_extract_eq, ← ProbComp.eval_bind,
      eval_hibeDelegateChainComp_extract_eq g₁ H₁ a msk (id.extend next hlt) rest hrest, hid]

end Probabilistic

end SchemeCore

end Cslib.Crypto.AIROM.SaltedHIBE
