/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Notation
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Pi

/-!
# Salted Random-Oracle Traceable Ring Signatures: Scheme Definitions and Oracle Computations

This module defines a salted random-oracle variant of the Fujisaki and Suzuki (PKC 2007)
traceable ring signature scheme over an additive `ZMod q`-module `(G, g)` with ring size `n < q`.
An issue tag `L = (issue, ring)` pairs an arbitrary issue identifier with an ordered ring
`ring : Fin n -> G`.

A single salted random oracle `H : Salt x (BaseQuery + ChalQuery) -> G x ZMod q` provides three
domain-separated hash functions under a public salt `a : Salt`:

* tag base `h = (H (a, inl (inl L))).1 : G`;
* message base `a0 = (H (a, inl (inr (L, m)))).1 : G`;
* challenge `c = (H (a, inr (L, m, a1, u, v))).2 : ZMod q`.

Correctness, tracing, binding, 2-special soundness, pigeonhole, and the special-HVZK coin
bijection live in `CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Algebra`.
Tracing takes already-verified signatures; each security experiment checks verification explicitly.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Core Records and Oracle Domain -/

/-- Issue tag `L = (issue, ring)` combining an issue identifier with an `n`-member public-key
ring. -/
@[ext] public structure SaltedTRSTag (Issue G : Type) (n : ℕ) : Type where
  /-- Issue or event identifier scoping traceability. -/
  issue : Issue
  /-- Ordered public keys forming the ring. -/
  ring : Fin n → G

/-- `DecidableEq` instance for `SaltedTRSTag`. -/
public instance instDecidableEqSaltedTRSTag {Issue G : Type} {n : ℕ}
    [DecidableEq Issue] [DecidableEq G] : DecidableEq (SaltedTRSTag Issue G n) := fun a b =>
  decidable_of_iff (a.issue = b.issue ∧ a.ring = b.ring) ⟨fun h => SaltedTRSTag.ext h.1 h.2,
    fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- `Fintype` instance for `SaltedTRSTag`. -/
public instance instFintypeSaltedTRSTag {Issue G : Type} {n : ℕ} [Fintype Issue] [Fintype G] :
    Fintype (SaltedTRSTag Issue G n) :=
  Fintype.ofEquiv (Issue × (Fin n → G))
    { toFun := fun ⟨issue, ring⟩ => ⟨issue, ring⟩
      invFun := fun t => (t.issue, t.ring)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Challenge-hash query `(tag, msg, a1, commitG, commitH)` for the 1-out-of-`n` Chaum-Pedersen
OR-proof. -/
@[ext] public structure SaltedTRSChalQuery (Issue M G : Type) (n : ℕ) : Type where
  /-- Issue tag `L = (issue, ring)`. -/
  tag : SaltedTRSTag Issue G n
  /-- Message being signed. -/
  msg : M
  /-- Affine tag-curve slope `a1`. -/
  a1 : G
  /-- First Chaum-Pedersen commitments `u i` relative to base `g`. -/
  commitG : Fin n → G
  /-- Second Chaum-Pedersen commitments `v i` relative to tag base `h`. -/
  commitH : Fin n → G

/-- `DecidableEq` instance for `SaltedTRSChalQuery`. -/
public instance instDecidableEqSaltedTRSChalQuery {Issue M G : Type} {n : ℕ}
    [DecidableEq Issue] [DecidableEq M] [DecidableEq G] :
    DecidableEq (SaltedTRSChalQuery Issue M G n) := fun a b =>
  decidable_of_iff (a.tag = b.tag ∧ a.msg = b.msg ∧ a.a1 = b.a1 ∧
      a.commitG = b.commitG ∧ a.commitH = b.commitH)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => SaltedTRSChalQuery.ext h1 h2 h3 h4 h5,
      fun h => h ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `Fintype` instance for `SaltedTRSChalQuery`. -/
public instance instFintypeSaltedTRSChalQuery {Issue M G : Type} {n : ℕ}
    [Fintype Issue] [Fintype M] [Fintype G] : Fintype (SaltedTRSChalQuery Issue M G n) :=
  Fintype.ofEquiv (SaltedTRSTag Issue G n × M × G × (Fin n → G) × (Fin n → G))
    { toFun := fun ⟨t, m, a1, u, v⟩ => ⟨t, m, a1, u, v⟩
      invFun := fun c => (c.tag, c.msg, c.a1, c.commitG, c.commitH)
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

/-- Unsalted base-hash query: left selects tag base `H_1(a, L)`, right selects message base
`H_2(a, L, m)`. -/
public abbrev SaltedTRSBaseQuery (Issue M G : Type) (n : ℕ) : Type :=
  SaltedTRSTag Issue G n ⊕ (SaltedTRSTag Issue G n × M)

/-- Full salted random-oracle domain `Salt x (BaseQuery + ChalQuery)`. -/
public abbrev SaltedTRSDomain (Salt Issue M G : Type) (n : ℕ) : Type :=
  Salt × (SaltedTRSBaseQuery Issue M G n ⊕ SaltedTRSChalQuery Issue M G n)

/-- `DecidableEq` instance for `SaltedTRSDomain`. -/
public instance instDecidableEqSaltedTRSDomain {Salt Issue M G : Type} {n : ℕ}
    [DecidableEq Salt] [DecidableEq Issue] [DecidableEq M] [DecidableEq G] :
    DecidableEq (SaltedTRSDomain Salt Issue M G n) :=
  letI : DecidableEq (SaltedTRSTag Issue G n) := instDecidableEqSaltedTRSTag
  letI : DecidableEq (SaltedTRSChalQuery Issue M G n) := instDecidableEqSaltedTRSChalQuery
  letI : DecidableEq (SaltedTRSBaseQuery Issue M G n) := instDecidableEqSum
  instDecidableEqProd

/-- `Fintype` instance for `SaltedTRSDomain`. -/
public instance instFintypeSaltedTRSDomain {Salt Issue M G : Type} {n : ℕ}
    [Fintype Salt] [Fintype Issue] [Fintype M] [Fintype G] :
    Fintype (SaltedTRSDomain Salt Issue M G n) :=
  letI : Fintype (SaltedTRSTag Issue G n) := instFintypeSaltedTRSTag
  letI : Fintype (SaltedTRSChalQuery Issue M G n) := instFintypeSaltedTRSChalQuery
  letI : Fintype (SaltedTRSBaseQuery Issue M G n) := instFintypeSum _ _
  instFintypeProd _ _

/-- Random-oracle output `G x ZMod q` carrying exact uniform `G` and `ZMod q` marginals. -/
public abbrev SaltedTRSOut (G : Type) (q : ℕ) : Type :=
  G × ZMod q

/-- Oracle-aided probabilistic computation over the salted TRS random oracle. -/
public abbrev SaltedTRSComp (Salt Issue M G : Type) (q n : ℕ) : Type → Type :=
  ProbOracleComp (fun _ : SaltedTRSDomain Salt Issue M G n => SaltedTRSOut G q)

/-- Traceable ring signature `(a1, chal, resp)` over a ring of size `n`. -/
@[ext] public structure SaltedTRSSig (G : Type) (q n : ℕ) : Type where
  /-- Affine tag-curve slope `a1 = (alpha pi)^(-1) * (sk * h - a0)`. -/
  a1 : G
  /-- Per-member OR-proof challenges `c i`. -/
  chal : Fin n → ZMod q
  /-- Per-member OR-proof responses `z i`. -/
  resp : Fin n → ZMod q
  deriving DecidableEq

/-- `Fintype` instance for `SaltedTRSSig`. -/
public instance instFintypeSaltedTRSSig {G : Type} {q n : ℕ} [Fintype G] [NeZero q] :
    Fintype (SaltedTRSSig G q n) :=
  Fintype.ofEquiv (G × (Fin n → ZMod q) × (Fin n → ZMod q))
    { toFun := fun ⟨a1, c, z⟩ => ⟨a1, c, z⟩
      invFun := fun s => (s.a1, s.chal, s.resp)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Public output of `saltedTrsTrace` comparing two signatures under the same issue tag. -/
public inductive SaltedTRSTraceResult (G : Type) : Type where
  /-- No matching tag-curve points (distinct signers). -/
  | independent
  /-- Identical tag curves (same signer, same message). -/
  | linked
  /-- Unique matching tag-curve index whose public key is `pk` (double-signing). -/
  | accused (pk : G)
  deriving DecidableEq

/-- Honest signing randomness: real-branch nonce `w` and simulated filler `(cOthers, zOthers)`. -/
@[ext] public structure SaltedTRSSignCoins (q n : ℕ) : Type where
  /-- Nonce `w` for the signer's real Chaum-Pedersen branch. -/
  nonce : ZMod q
  /-- Simulated challenges for all branches other than the signer's. -/
  cOthers : Fin n → ZMod q
  /-- Simulated responses for all branches other than the signer's. -/
  zOthers : Fin n → ZMod q
  deriving DecidableEq

/-- `Nonempty` instance for `SaltedTRSSignCoins`. -/
public instance instNonemptySaltedTRSSignCoins {q n : ℕ} : Nonempty (SaltedTRSSignCoins q n) :=
  ⟨⟨0, 0, 0⟩⟩

/-- `Fintype` instance for `SaltedTRSSignCoins`. -/
public instance instFintypeSaltedTRSSignCoins {q n : ℕ} [NeZero q] :
    Fintype (SaltedTRSSignCoins q n) :=
  Fintype.ofEquiv (ZMod q × (Fin n → ZMod q) × (Fin n → ZMod q))
    { toFun := fun ⟨w, c, z⟩ => ⟨w, c, z⟩
      invFun := fun r => (r.nonce, r.cOthers, r.zOthers)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Simulated OR-proof coins `(chal, resp)` for special-HVZK signing simulation. -/
@[ext] public structure SaltedTRSSimCoins (q n : ℕ) : Type where
  /-- Simulated challenges at every ring index. -/
  chal : Fin n → ZMod q
  /-- Simulated responses at every ring index. -/
  resp : Fin n → ZMod q
  deriving DecidableEq

/-- `Nonempty` instance for `SaltedTRSSimCoins`. -/
public instance instNonemptySaltedTRSSimCoins {q n : ℕ} : Nonempty (SaltedTRSSimCoins q n) :=
  ⟨⟨0, 0⟩⟩

/-- `Fintype` instance for `SaltedTRSSimCoins`. -/
public instance instFintypeSaltedTRSSimCoins {q n : ℕ} [NeZero q] :
    Fintype (SaltedTRSSimCoins q n) :=
  Fintype.ofEquiv ((Fin n → ZMod q) × (Fin n → ZMod q))
    { toFun := fun ⟨c, z⟩ => ⟨c, z⟩
      invFun := fun r => (r.chal, r.resp)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-! ### Oracle Projections and Pure Scheme -/

section Pure

variable {Salt Issue M G : Type} {q n : ℕ}

/-- Interpolation point `alpha i = (i.val + 1 : ZMod q)` for ring member `i : Fin n`. -/
@[expose] public def trsPoint (q : ℕ) {n : ℕ} (i : Fin n) : ZMod q :=
  ((i.val + 1 : ℕ) : ZMod q)

/-- Tag-base oracle evaluation `H_1(a, tag) : G`. -/
@[expose] public def trsTagBase (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (a : Salt) (tag : SaltedTRSTag Issue G n) : G :=
  (H (a, .inl (.inl tag))).1

/-- Message-base oracle evaluation `H_2(a, tag, m) : G`. -/
@[expose] public def trsMsgBase (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (a : Salt) (tag : SaltedTRSTag Issue G n) (m : M) : G :=
  (H (a, .inl (.inr (tag, m)))).1

/-- Challenge oracle evaluation `H_3(a, tag, m, a1, u, v) : ZMod q`. -/
@[expose] public def trsChal (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
    (a : Salt) (tag : SaltedTRSTag Issue G n) (m : M) (a1 : G) (u v : Fin n → G) : ZMod q :=
  (H (a, .inr ⟨tag, m, a1, u, v⟩)).2

/-- Affine tag-curve value `sigma i = a0 + alpha i * a1`. -/
@[expose] public def trsTagPoint (q : ℕ) [AddCommGroup G] [Module (ZMod q) G]
    (a0 a1 : G) (i : Fin n) : G :=
  a0 + trsPoint q i • a1

variable [AddCommGroup G] [Module (ZMod q) G]

/-- First Chaum-Pedersen commitment vector `u i = z i * g + c i * ring i`. -/
@[expose] public def trsCommitG (g : G) (tag : SaltedTRSTag Issue G n)
    (sig : SaltedTRSSig G q n) : Fin n → G :=
  fun i => sig.resp i • g + sig.chal i • tag.ring i

/-- Second Chaum-Pedersen commitment vector `v i = z i * h + c i * sigma i`. -/
@[expose] public def trsCommitH (h a0 : G) (sig : SaltedTRSSig G q n) : Fin n → G :=
  fun i => sig.resp i • h + sig.chal i • trsTagPoint q a0 sig.a1 i

/-- Value of the affine line through `(0, a0)` and `(alpha j, t_j)` evaluated at `alpha i`. -/
@[expose] public def trsLineEval (q : ℕ) [Module (ZMod q) G] [Fact q.Prime]
    (i j : Fin n) (a0 tj : G) : G :=
  (1 - trsPoint q i * (trsPoint q j)⁻¹) • a0 + (trsPoint q i * (trsPoint q j)⁻¹) • tj

/-- Slope `a1 = (alpha pi)^(-1) * (sk * h - a0)` computed by honest signer `pi`. -/
@[expose] public def trsSignSlope [Fact q.Prime] (h a0 : G) (π : Fin n) (sk : ZMod q) : G :=
  (trsPoint q π)⁻¹ • (sk • h - a0)

/-- First commitment vector prepared by honest signer `pi` before querying the challenge hash. -/
@[expose] public def trsPreCommitG (g : G) (tag : SaltedTRSTag Issue G n) (π : Fin n)
    (coins : SaltedTRSSignCoins q n) : Fin n → G :=
  fun i => if i = π then coins.nonce • g else coins.zOthers i • g + coins.cOthers i • tag.ring i

/-- Second commitment vector prepared by honest signer `pi` before querying the challenge hash. -/
@[expose] public def trsPreCommitH (h a0 a1 : G) (π : Fin n)
    (coins : SaltedTRSSignCoins q n) : Fin n → G :=
  fun i => if i = π then coins.nonce • h
    else coins.zOthers i • h + coins.cOthers i • trsTagPoint q a0 a1 i

/-- Assemble the final signature from the slope `a1`, signer `(pi, sk)`, coins, and master
challenge `c`. -/
@[expose] public def trsFinishSig (a1 : G) (π : Fin n) (sk : ZMod q)
    (coins : SaltedTRSSignCoins q n) (c : ZMod q) : SaltedTRSSig G q n :=
  let cπ := c - ∑ i ∈ Finset.univ.erase π, coins.cOthers i
  ⟨a1, Function.update coins.cOthers π cπ, Function.update coins.zOthers π (coins.nonce - cπ * sk)⟩

/-- Pure signing algorithm given oracle `H`, salt `a`, issue tag `tag`, message `m`, signer
`(pi, sk)`, and signing coins `coins`. -/
@[expose] public def saltedTrsSign [Fact q.Prime] (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (π : Fin n) (sk : ZMod q)
    (coins : SaltedTRSSignCoins q n) : SaltedTRSSig G q n :=
  let h := trsTagBase H a tag
  let a0 := trsMsgBase H a tag m
  let a1 := trsSignSlope h a0 π sk
  let c := trsChal H a tag m a1 (trsPreCommitG g tag π coins) (trsPreCommitH h a0 a1 π coins)
  trsFinishSig a1 π sk coins c

/-- Pure verification algorithm: accepts iff `H_3(a, tag, m, a1, u, v) = sum i, sig.chal i`. -/
@[expose] public def saltedTrsVerify (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (sig : SaltedTRSSig G q n) : Bool :=
  let h := trsTagBase H a tag
  let a0 := trsMsgBase H a tag m
  decide (trsChal H a tag m sig.a1 (trsCommitG g tag sig) (trsCommitH h a0 sig) =
    ∑ i : Fin n, sig.chal i)

/-- Matching ring indices for two signatures given their message bases `a0_1` and `a0_2`. -/
@[expose] public def trsTraceHits (q n : ℕ) [Module (ZMod q) G] [DecidableEq G]
    (a0₁ a0₂ a1₁ a1₂ : G) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (trsTagPoint q a0₁ a1₁ i = trsTagPoint q a0₂ a1₂ i)

/-- Public tracing algorithm given precomputed message bases `a0_1` and `a0_2`. -/
@[expose] public def saltedTrsTraceOfBases [DecidableEq G] (tag : SaltedTRSTag Issue G n)
    (a0₁ a0₂ : G) (sig₁ sig₂ : SaltedTRSSig G q n) : SaltedTRSTraceResult G :=
  if a0₁ = a0₂ ∧ sig₁.a1 = sig₂.a1 then .linked
  else match trsTraceHits q n a0₁ a0₂ sig₁.a1 sig₂.a1 with
    | [] => .independent
    | [i] => .accused (tag.ring i)
    | _ => .linked

/-- Public tracing algorithm comparing two signatures `(m_1, sig_1)` and `(m_2, sig_2)` under the
same issue tag `tag`. Assumes both signatures are verified separately. -/
@[expose] public def saltedTrsTrace [DecidableEq G]
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m₁ : M) (sig₁ : SaltedTRSSig G q n)
    (m₂ : M) (sig₂ : SaltedTRSSig G q n) : SaltedTRSTraceResult G :=
  saltedTrsTraceOfBases tag (trsMsgBase H a tag m₁) (trsMsgBase H a tag m₂) sig₁ sig₂

end Pure

/-! ### Oracle Computations and Query Bounds -/

section Comp

variable {Salt Issue M G : Type} {q n : ℕ}

/-- Sequentially query an oracle on `f 0, ..., f (m - 1)`. -/
@[expose] public def queryFin {D R : Type} :
    {m : ℕ} → (Fin m → D) → ProbOracleComp (fun _ : D => R) (Fin m → R)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do
    let r0 ← ProbOracleComp.query (f 0)
    let rs ← queryFin (fun i => f i.succ)
    pure (Fin.cons r0 rs)

/-- Running `queryFin f` against a fixed oracle `H` returns `fun i => H (f i)`. -/
@[simp] public theorem run_queryFin {D R : Type} (H : D → R) :
    ∀ {m : ℕ} (f : Fin m → D),
      (queryFin f).run (fun d => pure (H d)) = pure (fun i => H (f i))
  | 0, _ => by
    simp only [queryFin, run_pure]
    exact congrArg pure (funext fun x => Fin.elim0 x)
  | _ + 1, f => by
    simp only [queryFin, run_bind, run_query, pure_bind, run_queryFin H, run_pure]
    exact congrArg pure (funext fun i => by cases i using Fin.cases <;> rfl)

/-- `queryFin f` has cost `sum i, cost (f i)` under any oracle-query cost function. -/
public theorem isCostBounded_queryFin {D R : Type} (cost : D → ℕ) :
    ∀ {m : ℕ} (f : Fin m → D),
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) (queryFin (R := R) f)
        (∑ i : Fin m, cost (f i))
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | m + 1, f => by
    rw [Fin.sum_univ_succ]
    refine OracleComp.IsCostBounded.bind (m := ∑ i : Fin m, cost (f i.succ))
      (OracleComp.IsCostBounded.query (Sum.inr (f 0))) fun _ => ?_
    exact ((isCostBounded_queryFin cost (fun i => f i.succ)).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero _).le

/-- `queryFin f` makes at most `m` oracle queries. -/
public theorem isQueryBounded_queryFin {D R : Type} {m : ℕ} (f : Fin m → D) :
    (queryFin (R := R) f).IsQueryBounded m := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    isCostBounded_queryFin (R := R) (fun _ => 1) f

variable [AddCommGroup G] [Module (ZMod q) G]

/-- Oracle computation for honest signing with explicit signing coins (3 oracle queries). -/
@[expose] public def saltedTrsSignComp [Fact q.Prime] (g : G) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (π : Fin n) (sk : ZMod q)
    (coins : SaltedTRSSignCoins q n) : SaltedTRSComp Salt Issue M G q n (SaltedTRSSig G q n) := do
  let hOut ← ProbOracleComp.query (a, .inl (.inl tag))
  let a0Out ← ProbOracleComp.query (a, .inl (.inr (tag, m)))
  let a1 := trsSignSlope hOut.1 a0Out.1 π sk
  let cOut ← ProbOracleComp.query (a, .inr ⟨tag, m, a1,
    trsPreCommitG g tag π coins, trsPreCommitH hOut.1 a0Out.1 a1 π coins⟩)
  pure (trsFinishSig a1 π sk coins cOut.2)

/-- Oracle computation for randomized honest signing (3 oracle queries). -/
@[expose] public noncomputable def saltedTrsSignRand [Fact q.Prime] (g : G) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (π : Fin n) (sk : ZMod q) :
    SaltedTRSComp Salt Issue M G q n (SaltedTRSSig G q n) := do
  let coins ← ProbOracleComp.sample ($ᵗ SaltedTRSSignCoins q n)
  saltedTrsSignComp g a tag m π sk coins

/-- Oracle computation for verification (3 oracle queries). -/
@[expose] public def saltedTrsVerifyComp (g : G) (a : Salt) (tag : SaltedTRSTag Issue G n)
    (m : M) (sig : SaltedTRSSig G q n) : SaltedTRSComp Salt Issue M G q n Bool := do
  let hOut ← ProbOracleComp.query (a, .inl (.inl tag))
  let a0Out ← ProbOracleComp.query (a, .inl (.inr (tag, m)))
  let cOut ← ProbOracleComp.query (a, .inr ⟨tag, m, sig.a1,
    trsCommitG g tag sig, trsCommitH hOut.1 a0Out.1 sig⟩)
  pure (decide (cOut.2 = ∑ i : Fin n, sig.chal i))

/-- Running `saltedTrsSignComp` against a fixed oracle matches `saltedTrsSign`. -/
@[simp] public theorem run_saltedTrsSignComp [Fact q.Prime] (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (π : Fin n) (sk : ZMod q)
    (coins : SaltedTRSSignCoins q n) :
    (saltedTrsSignComp g a tag m π sk coins).run (fun d => pure (H d)) =
      pure (saltedTrsSign g H a tag m π sk coins) := by
  simp [saltedTrsSignComp, saltedTrsSign, trsTagBase, trsMsgBase, trsChal]

/-- Running `saltedTrsVerifyComp` against a fixed oracle matches `saltedTrsVerify`. -/
@[simp] public theorem run_saltedTrsVerifyComp (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (sig : SaltedTRSSig G q n) :
    (saltedTrsVerifyComp g a tag m sig).run (fun d => pure (H d)) =
      pure (saltedTrsVerify g H a tag m sig) := by
  simp only [saltedTrsVerifyComp, saltedTrsVerify, trsTagBase, trsMsgBase, trsChal, run_bind,
    run_query, pure_bind, run_pure]
  exact congrArg pure (decide_eq_decide.mpr Iff.rfl)

/-- `saltedTrsSignComp` makes at most 3 oracle queries. -/
public theorem isQueryBounded_saltedTrsSignComp [Fact q.Prime] (g : G) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (π : Fin n) (sk : ZMod q)
    (coins : SaltedTRSSignCoins q n) :
    (saltedTrsSignComp (Salt := Salt) (Issue := Issue) (M := M) g a tag m π sk coins
      ).IsQueryBounded 3 :=
  ((IsQueryBounded.query _).bind (m := 2) fun _ =>
    ((IsQueryBounded.query _).bind (m := 1) fun _ =>
      ((IsQueryBounded.query _).bind (m := 0) fun _ =>
        .pure _ 0).mono (by omega)).mono (by omega)).mono (by omega)

/-- `saltedTrsSignRand` makes at most 3 oracle queries. -/
public theorem isQueryBounded_saltedTrsSignRand [Fact q.Prime] (g : G) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (π : Fin n) (sk : ZMod q) :
    (saltedTrsSignRand (Salt := Salt) (Issue := Issue) (M := M) g a tag m π sk
      ).IsQueryBounded 3 :=
  ((IsQueryBounded.sample _).bind fun coins =>
    isQueryBounded_saltedTrsSignComp g a tag m π sk coins).mono (Nat.zero_add 3).le

/-- `saltedTrsVerifyComp` makes at most 3 oracle queries. -/
public theorem isQueryBounded_saltedTrsVerifyComp (g : G) (a : Salt)
    (tag : SaltedTRSTag Issue G n) (m : M) (sig : SaltedTRSSig G q n) :
    (saltedTrsVerifyComp (Salt := Salt) (Issue := Issue) (M := M) g a tag m sig
      ).IsQueryBounded 3 :=
  ((IsQueryBounded.query _).bind (m := 2) fun _ =>
    ((IsQueryBounded.query _).bind (m := 1) fun _ =>
      ((IsQueryBounded.query _).bind (m := 0) fun _ =>
        .pure _ 0).mono (by omega)).mono (by omega)).mono (by omega)

end Comp

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
