/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Internal.Slice
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Zero-Query (`T = 0`) Unconditional `BF-ROM` Bounds for Salted FROST

Proves the unconditional `T = 0` `(P, 0)`-`BF-ROM` unforgeability bounds `P / |Salt| + 1 / |F|`
for both adaptive `q`-signing-query `EUF-CMA` and key-only `EUF-KOA` salted FROST signatures over
any additive `F`-module `(G, g)` with `g != 0`, with zero discrete-log term.

On every salt `a` outside the at most `P` salts touched by `O.fixed`,
`BitFixingOracle.toPMF_bind_bind_extend` decouples the salt-`a` oracle slice into an independent
uniform function `h : FrostROInput Party G M -> F`. A cylinder-mass induction maintains that every
previously queried `.sig` input in the conditioned set `J` belongs to the signed-message log, so
any fresh forgery message `m not in log` faces a uniform challenge `c in F` that satisfies the
Schnorr verification equation for at most one scalar `c`. The key-only bound follows by viewing a
key-only adversary as an adaptive adversary that forges immediately.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.bfrom_frost_zero_le`: unconditional `(P, 0)`-`BF-ROM` adaptive
  `EUF-CMA` bound `P / |Salt| + 1 / |F|`.
* `Cslib.Crypto.AIROM.SaltedFROST.bfrom_frostKoa_zero_le`: unconditional `(P, 0)`-`BF-ROM`
  key-only `EUF-KOA` bound `P / |Salt| + 1 / |F|`.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.AIROM.SaltedFROST.Internal
open scoped NNReal ENNReal Probability

/-! ### Cylinder-Mass Induction for `T = 0` -/

section ZeroQuery

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [AddCommGroup G] [Module F G] in
private theorem cylinderAcc_slice_query_le
    (J : Finset (FrostROInput Party G M)) (z : FrostROInput Party G M → F)
    (x : FrostROInput Party G M) (C : ℝ)
    (cont : F → ProbOracleComp (fun _ : FrostROInput Party G M => F) Bool)
    (hstep : ∀ J' z', (∀ y ∈ J', y = x ∨ y ∈ J) →
      ∀ v, cylinderAcc (uniformOracle (FrostROInput Party G M) F) J' z' (cont v) ≤
        C / (Fintype.card F : ℝ) ^ J'.card) :
    cylinderAcc (uniformOracle (FrostROInput Party G M) F) J z
      (ProbOracleComp.query x >>= cont) ≤ C / (Fintype.card F : ℝ) ^ J.card := by
  have hF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr x) >>= cont) ≤ _
  by_cases hx : x ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hx]
    exact hstep J z (fun _ hy => Or.inr hy) (z x)
  · rw [cylinderAcc_split_coord _ z hx]
    calc ∑ v : F, cylinderAcc (uniformOracle (FrostROInput Party G M) F) (insert x J)
            (Function.update z x v) (cont v)
        ≤ ∑ _v : F, C / (Fintype.card F : ℝ) ^ (J.card + 1) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h := hstep (insert x J) (Function.update z x v)
            (fun _ hy => Finset.mem_insert.mp hy) v
          rwa [Finset.card_insert_of_notMem hx] at h
      _ = C / (Fintype.card F : ℝ) ^ J.card := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          field_simp [hF.ne']

omit [Fintype Salt] [Nonempty Salt] in
private theorem cylinderAcc_frostVerify_le {Salt' : Type} [DecidableEq Salt']
    {g : G} (hg : g ≠ 0) (sk : Fˣ) (log : List M)
    (J : Finset (FrostROInput Party G M)) (z : FrostROInput Party G M → F)
    (m : M) (sig : SaltedFrostSig Salt' G F) (a : Salt')
    (hinv : ∀ pk R m', FrostROInput.sig pk R m' ∈ J → m' ∈ log) :
    cylinderAcc (uniformOracle (FrostROInput Party G M) F) J z
      (ProbOracleComp.query (.sig ((sk : F) • g) sig.R m) >>= fun c =>
        pure (decide (m ∉ log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • ((sk : F) • g)))) ≤
      (1 / (Fintype.card F : ℝ)) / (Fintype.card F : ℝ) ^ J.card := by
  have hpk : (sk : F) • g ≠ 0 := smul_ne_zero sk.ne_zero hg
  by_cases hm : m ∈ log
  · refine cylinderAcc_slice_query_le J z _ _ _ fun J' z' _ c => ?_
    rw [decide_eq_false fun h => h.1 hm, cylinderAcc_pure_false]
    positivity
  · have hx : FrostROInput.sig ((sk : F) • g) sig.R m ∉ J := fun hmem => hm (hinv _ _ _ hmem)
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr _) >>= _) ≤ _
    rw [cylinderAcc_split_coord _ z hx]
    by_cases hex : ∃ c0 : F, sig.z • g = sig.R + c0 • ((sk : F) • g)
    · obtain ⟨c0, hc0⟩ := hex
      rw [Finset.sum_eq_single c0]
      · by_cases hs : sig.salt = a
        · rw [decide_eq_true ⟨hm, hs, hc0⟩, cylinderAcc_pure_true,
            uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hx, pow_succ, div_div,
            mul_comm]
        · rw [decide_eq_false (fun h => hs h.2.1), cylinderAcc_pure_false]
          positivity
      · intro c _ hne
        rw [decide_eq_false fun h => hne (smul_left_injective F hpk
          (add_left_cancel (h.2.2.symm.trans hc0))), cylinderAcc_pure_false]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hnone : ∀ c : F,
          decide (m ∉ log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • ((sk : F) • g)) = false :=
        fun c => decide_eq_false fun h => hex ⟨c, h.2.2⟩
      simp_rw [hnone, cylinderAcc_pure_false, Finset.sum_const_zero]
      positivity

private noncomputable def frostSliceQueryRho
    (a : Salt) (m : M) (B : CommitList Party G) (quorum : Finset Party) :
    List Party → ProbOracleComp (fun _ : FrostROInput Party G M => F) (Party → F)
  | [] => pure fun _ => 0
  | i :: ps => do
    let rest ← frostSliceQueryRho a m B quorum ps
    if i ∈ quorum then
      let r ← ProbOracleComp.query (.rho i m B)
      return Function.update rest i r
    else
      return rest

private noncomputable def frostSliceLoop
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : Fˣ)
    (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (parties : List Party)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ℕ → List M → Option (FrostSignReply Party G F State) →
      ProbOracleComp (fun _ : FrostROInput Party G M => F) Bool
  | rem, log, reply => do
    let C := Shamir.Feldman.commit params g r (sk : F)
    let corruptShares : I → F := fun i => Shamir.share params r (sk : F) i.val
    let resp ← ProbOracleComp.sample ((Badv ⟨C, corruptShares, a, reply⟩).run fun q => pure (H0 q))
    match resp with
    | .forge m sig =>
      let c ← ProbOracleComp.query (.sig ((sk : F) • g) sig.R m)
      return decide (m ∉ log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • ((sk : F) • g))
    | .sign quorum m corruptCommits nextState =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        if params.threshold + 1 ≤ quorum.card then
          let nonces ← ProbOracleComp.sample ($ᵗ (Party → NoncePair F))
          let honestC := fun i => commitNonces g (nonces i)
          let commits := mergeCommits I honestC corruptCommits
          let B := toCommitList quorum commits
          let rho ← frostSliceQueryRho a m B quorum parties
          let R := groupCommit quorum commits rho
          let c ← ProbOracleComp.query (.sig ((sk : F) • g) R m)
          let shares := fun i =>
            partialSign (nonces i) (rho i) (shamirWeight params quorum i)
              (Shamir.share params r (sk : F) i) c
          let rep : FrostSignReply Party G F State :=
            { state := nextState
              honestCommits := fun i => if i ∈ quorum ∧ i ∉ I then some (honestC i) else none
              honestShares := fun i => if i ∈ quorum ∧ i ∉ I then some (shares i) else none }
          frostSliceLoop params I g sk r a H0 parties Badv rem' (m :: log) (some rep)
        else
          return false

omit [Fintype F] [DecidableEq F] [Fintype Party] [AddCommGroup G] [Module F G]
  [Fintype G] [DecidableEq G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M]
  [DecidableEq M] in
private theorem run_frostSliceQueryRho
    (a : Salt) (H0 : Salt × FrostROInput Party G M → F) (h : FrostROInput Party G M → F)
    (m : M) (B : CommitList Party G) (quorum : Finset Party) (ps : List Party) :
    (frostSliceQueryRho (F := F) a m B quorum ps).run (fun x => pure (h x)) =
      (queryRhoList (F := F) a m B quorum ps).run (fun q => pure (plantFrostSlice a H0 h q)) := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    simp only [frostSliceQueryRho, queryRhoList, run_bind, ih]
    refine congrArg (_ >>= ·) (funext fun rest => ?_)
    by_cases hi : i ∈ quorum
    · simp [hi]
    · simp [hi]

omit [DecidableEq F] [Fintype G] [Fintype M] [Fintype Salt] [Nonempty Salt] in
private theorem eval_frostLoop_zero_eq_slice
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : Fˣ)
    (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (h : FrostROInput Party G M → F) (parties : List Party)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded 0) :
    ∀ (rem : ℕ) (log : List M) (reply : Option (FrostSignReply Party G F State)),
      ProbComp.eval ((frostLoop params I g (sk : F) r a parties Badv rem log reply).run
          fun q => pure (plantFrostSlice a H0 h q)) =
        ProbComp.eval ((frostSliceLoop params I g sk r a H0 parties Badv rem log reply).run
          fun x => pure (h x))
  | rem, log, reply => by
    rw [frostLoop, frostSliceLoop, run_bind, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_bind, eval_run_eq_of_isQueryBounded_zero (hB _) (plantFrostSlice a H0 h) H0]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | forge m sig =>
      simp only [run_bind, run_query, run_pure, pure_bind, plantFrostSlice_self]
    | sign quorum m corruptCommits nextState =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        dsimp only
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · simp only [hauth, ↓reduceIte, run_bind, run_sample, run_query,
            run_frostSliceQueryRho a H0 h m _ quorum parties, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.pure_bind, plantFrostSlice_self]
          refine congrArg (PMF.bind _) (funext fun nonces =>
            congrArg (PMF.bind _) (funext fun rho => ?_))
          exact eval_frostLoop_zero_eq_slice params I g sk r a H0 h parties hB rem' (m :: log) _
        · simp [hauth]

omit [AddCommGroup G] [Module F G] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem cylinderAcc_frostSliceQueryRho_le
    (a : Salt) (m : M) (B : CommitList Party G) (quorum : Finset Party) (ps : List Party)
    (log : List M) (cont : (Party → F) → ProbOracleComp (fun _ : FrostROInput Party G M => F) Bool)
    {C : ℝ}
    (hcont : ∀ (J' : Finset (FrostROInput Party G M)) (z' : FrostROInput Party G M → F)
      (rho : Party → F),
      (∀ pk R m', FrostROInput.sig pk R m' ∈ J' → m' ∈ log) →
      cylinderAcc (uniformOracle (FrostROInput Party G M) F) J' z' (cont rho) ≤
        C / (Fintype.card F : ℝ) ^ J'.card) :
    ∀ (J : Finset (FrostROInput Party G M)) (z : FrostROInput Party G M → F),
      (∀ pk R m', FrostROInput.sig pk R m' ∈ J → m' ∈ log) →
      cylinderAcc (uniformOracle (FrostROInput Party G M) F) J z
        (frostSliceQueryRho (F := F) a m B quorum ps >>= cont) ≤
        C / (Fintype.card F : ℝ) ^ J.card := by
  induction ps generalizing cont with
  | nil =>
    intro J z hinv
    exact hcont J z (fun _ => 0) hinv
  | cons i ps ih =>
    intro J z hinv
    let cont1 : (Party → F) → ProbOracleComp (fun _ : FrostROInput Party G M => F) Bool :=
      fun rest =>
        if i ∈ quorum then
          ProbOracleComp.query (.rho i m B) >>= fun rv => cont (Function.update rest i rv)
        else cont rest
    have hstep : ∀ (J' : Finset (FrostROInput Party G M)) (z' : FrostROInput Party G M → F)
        (rest : Party → F),
        (∀ pk R m', FrostROInput.sig pk R m' ∈ J' → m' ∈ log) →
        cylinderAcc (uniformOracle (FrostROInput Party G M) F) J' z' (cont1 rest) ≤
          C / (Fintype.card F : ℝ) ^ J'.card := by
      intro J' z' rest hinv'
      dsimp only [cont1]
      by_cases hi : i ∈ quorum
      · rw [ite_eq_left hi]
        refine cylinderAcc_slice_query_le J' z' (.rho i m B) C _ fun J'' z'' hsub v => ?_
        refine hcont J'' z'' (Function.update rest i v) fun pk R m' hmem => ?_
        rcases hsub _ hmem with heq | hmem'
        · cases heq
        · exact hinv' pk R m' hmem'
      · rw [ite_eq_right hi]
        exact hcont J' z' rest hinv'
    have heq : (frostSliceQueryRho (F := F) a m B quorum (i :: ps) >>= cont) =
        (frostSliceQueryRho (F := F) a m B quorum ps >>= cont1) := by
      simp only [frostSliceQueryRho, bind_assoc, cont1]
      refine congrArg (_ >>= ·) (funext fun rest => ?_)
      by_cases hi : i ∈ quorum
      · simp [hi]
      · simp [hi]
    rw [heq]
    exact ih cont1 hstep J z hinv

omit [Fintype Salt] [Nonempty Salt] in
private theorem cylinderAcc_frostSliceLoop_le
    (params : Shamir.Params F Party) (I : Finset Party) {g : G} (hg : g ≠ 0) (sk : Fˣ)
    (r : Shamir.Randomness params) (a : Salt) (H0 : Salt × FrostROInput Party G M → F)
    (parties : List Party)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ∀ (rem : ℕ) (log : List M) (reply : Option (FrostSignReply Party G F State))
      (J : Finset (FrostROInput Party G M)) (z : FrostROInput Party G M → F),
      (∀ pk R m', FrostROInput.sig pk R m' ∈ J → m' ∈ log) →
      cylinderAcc (uniformOracle (FrostROInput Party G M) F) J z
        (frostSliceLoop params I g sk r a H0 parties Badv rem log reply) ≤
        (1 / (Fintype.card F : ℝ)) / (Fintype.card F : ℝ) ^ J.card
  | rem, log, reply, J, z, hinv => by
    unfold frostSliceLoop
    refine cylinderAcc_sample_le _ _ _ _ _ fun resp => ?_
    cases resp with
    | forge m sig => exact cylinderAcc_frostVerify_le hg sk log J z m sig a hinv
    | sign quorum m corruptCommits nextState =>
      cases rem with
      | zero =>
        rw [cylinderAcc_pure_false]
        positivity
      | succ rem' =>
        dsimp only
        by_cases hauth : params.threshold + 1 ≤ quorum.card
        · rw [ite_eq_left hauth]
          refine cylinderAcc_sample_le _ _ _ _ _ fun nonces => ?_
          refine cylinderAcc_frostSliceQueryRho_le a m _ quorum parties log _ ?_ J z hinv
          intro J' z' rho hinv'
          refine cylinderAcc_slice_query_le J' z' _ (1 / (Fintype.card F : ℝ)) _
            fun J'' z'' hsub c => ?_
          exact cylinderAcc_frostSliceLoop_le params I hg sk r a H0 parties Badv rem' (m :: log) _
            J'' z'' fun pk R m' hmem => by
              rcases hsub _ hmem with heq | hmem'
              · cases heq
                exact List.mem_cons_self
              · exact List.mem_cons_of_mem m (hinv' pk R m' hmem')
        · rw [ite_eq_right hauth, cylinderAcc_pure_false]
          positivity

/-- **Zero-Query (`T = 0`) Unconditional `BF-ROM` Salted FROST `EUF-CMA` Bound.** Any
`0`-RO-query adaptive `q`-signing-query adversary forges with probability at most
`P / |Salt| + 1 / |F|` against any `P`-bit-fixing oracle `O` (with no discrete-log term). -/
public theorem bfrom_frost_zero_le {P q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (frostExp params I g q) Badv) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) := by
  have hsplit : (Game.succProbability (bfromGame O (frostExp params I g q) Badv) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ *
        ∑ r : Shamir.Randomness params,
          (Game.succProbability (bfromGame (γ := Unit) O (fun _ => do
            let a ← ProbOracleComp.sample ($ᵗ Salt)
            frostLoop params I g (sk : F) r a (Finset.univ : Finset Party).toList Badv q [] none)
            (fun _ => pure ())) : ℝ) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [Game.coe_succProbability, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal, frostExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun sk _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun H _ => by
          simp only [mul_left_comm]))
  have hFne : (Fintype.card Fˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
  have hRne : (Fintype.card (Shamir.Randomness params) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Shamir.Randomness params)
  rw [hsplit]
  have h1 : ∀ sk : Fˣ, (Fintype.card (Shamir.Randomness params) : ℝ)⁻¹ *
      ∑ r : Shamir.Randomness params,
        (Game.succProbability (bfromGame (γ := Unit) O (fun _ => do
          let a ← ProbOracleComp.sample ($ᵗ Salt)
          frostLoop params I g (sk : F) r a (Finset.univ : Finset Party).toList Badv q [] none)
          (fun _ => pure ())) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) := fun sk => by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
      bfrom_frost_salt_split_le (ε := 1 / (Fintype.card F : ℝ)) O _
        (div_nonneg zero_le_one (Nat.cast_nonneg _)) fun a H0 => by
        have hbody (h : FrostROInput Party G M → F) :
            Pr[(frostLoop params I g (sk : F) r a (Finset.univ : Finset Party).toList
                Badv q [] none).run fun x => pure (plantFrostSlice a H0 h x)] =
            Pr[(frostSliceLoop params I g sk r a H0 (Finset.univ : Finset Party).toList
                Badv q [] none).run fun x => pure (h x)] := by
          have he := eval_frostLoop_zero_eq_slice params I g sk r a H0 h
            (Finset.univ : Finset Party).toList hB q [] none
          exact congrArg (fun ν : PMF Bool => (ν true).toReal) he
        simp_rw [hbody]
        have hc := cylinderAcc_frostSliceLoop_le params I hg sk r a H0
          (Finset.univ : Finset Party).toList Badv q [] none ∅ (fun _ => 0)
          (fun _ _ _ h => (Finset.notMem_empty _ h).elim)
        simpa only [cylinderAcc_empty, evalAgainstOracle, uniformOracle,
          Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
          Finset.card_empty, pow_zero, div_one, ← Finset.mul_sum] using hc)
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hRne,
      one_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ => h1 sk)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]

/-- View a key-only adversary as an adaptive adversary that forges immediately. -/
private def koaAsCma {params : Shamir.Params F Party} {I : Finset Party}
    (Badv : SaltedFrostKoaOnline F Party G Salt M params I) :
    SaltedFrostOnline F Party G Salt M Unit params I :=
  fun ch => Badv ⟨ch.commit, ch.corruptShares, ch.salt⟩ >>= fun p => pure (.forge p.1 p.2)

omit [Fintype G] [Fintype M] in
/-- The key-only experiment is the adaptive experiment of `koaAsCma` with no signing query. -/
private theorem frostKoaExp_eq_frostExp (params : Shamir.Params F Party) (I : Finset Party)
    (g : G) (Badv : SaltedFrostKoaOnline F Party G Salt M params I) :
    frostKoaExp params I g Badv = frostExp params I g 0 (koaAsCma Badv) := by
  unfold frostKoaExp frostExp
  refine congrArg _ (funext fun sk => congrArg _ (funext fun r => congrArg _ (funext fun a => ?_)))
  rw [frostLoop]
  simp [koaAsCma]

/-- **Zero-Query (`T = 0`) Unconditional `BF-ROM` Salted FROST `EUF-KOA` Bound.** Any
`0`-RO-query key-only adversary forges with probability at most `P / |Salt| + 1 / |F|` against any
`P`-bit-fixing oracle `O`. -/
public theorem bfrom_frostKoa_zero_le {P : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) {g : G} (hg : g ≠ 0)
    (O : BitFixingOracle (Salt × FrostROInput Party G M) F P)
    {Badv : SaltedFrostKoaOnline F Party G Salt M params I}
    (hB : ∀ c, (Badv c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (frostKoaExp params I g) Badv) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) := by
  rw [bfromGame, frostKoaExp_eq_frostExp]
  exact bfrom_frost_zero_le params I hg O fun _ => ((hB _).bind fun _ => .pure _ 0).mono le_rfl

end ZeroQuery

end Cslib.Crypto.AIROM.SaltedFROST
