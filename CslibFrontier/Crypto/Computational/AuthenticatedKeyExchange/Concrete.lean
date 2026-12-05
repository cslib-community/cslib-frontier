/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Static
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
public import CslibFrontier.Tactic.PPT

/-!
# Authenticated key exchange: concrete static security and active finite-query separation

Concrete game views `Protocol.staticRealGame` and `Protocol.staticIdealGame` for
`Cslib.Crypto.AKE.Protocol` evaluated under `Game.IndistinguishableWithin`, concrete-to-asymptotic
bridges to `Protocol.StaticallySecureWith` and `Protocol.StaticallySecure`, a general `0`-error
static security theorem for protocols whose steps never terminate with `.finished`, and a
parameterized predictable-key protocol separated by a `3`-query active attack over arbitrary
resource predicates `{Within}`.

## Main definitions

* `Cslib.Crypto.AKE.Protocol.staticRealGame`, `Protocol.staticIdealGame`: Experiment 0 and
  Experiment 1 game families for `Protocol`.
* `Cslib.Crypto.AKE.constKeyAKE`: parameterized protocol outputting predictable constant key
  `0^{kl n}` with its own identity as partner.
* `Cslib.Crypto.AKE.constKeyAttack`: `3`-query active adversary separating `constKeyAKE`.

## Main results

* `Cslib.Crypto.AKE.Protocol.staticallySecureWith_of_indistinguishableWithin`,
  `Protocol.staticallySecureWith_of_queryBounded`,
  `Protocol.staticallySecureWith_of_timeAndQueryBounded`,
  `Protocol.staticallySecure_of_indistinguishableWithin`,
  `Protocol.staticallySecure_of_queryBounded`, `Protocol.staticallySecure_of_timeAndQueryBounded`:
  concrete-to-asymptotic bridges.
* `Cslib.Crypto.AKE.indistinguishableWithin_of_never_finished`,
  `Cslib.Crypto.AKE.staticallySecure_of_never_finished`: `0`-error concrete and asymptotic static
  security whenever `P.step` never places `.finished` in its support.
* `Cslib.Crypto.AKE.staticAdvantage_constKeyAttack_ge`,
  `Cslib.Crypto.AKE.not_indistinguishableWithin_constKeyAKE`,
  `Cslib.Crypto.AKE.not_exists_indistinguishableWithin_constKeyAKE`,
  `Cslib.Crypto.AKE.not_staticallySecure_constKeyAKE`: concrete `1 - 2⁻¹ ^ kl n` active attack
  lower bound and universal-`{Within}` plus asymptotic refutations.
-/

public section

namespace Cslib.Crypto.AKE

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete Experiment 0 and Experiment 1 games and asymptotic bridges -/

/-- Experiment 0 real-world game for `P` at security parameter `n`. -/
@[expose]
noncomputable def Protocol.staticRealGame (P : Protocol) : Adversary → ℕ → Game :=
  fun adversary n => ProbComp.eval (P.run none adversary n)

/-- Experiment 1 ideal-world game for `P` and partner function `pf` at security parameter `n`. -/
@[expose]
noncomputable def Protocol.staticIdealGame (P : Protocol) (pf : PartnerFunction) :
    Adversary → ℕ → Game :=
  fun adversary n => ProbComp.eval (P.run (some { partner := pf n }) adversary n)

/-- General concrete-to-asymptotic bridge for `Protocol.StaticallySecureWith`. -/
theorem Protocol.staticallySecureWith_of_indistinguishableWithin {Resource : Type*}
    {P : Protocol} {pf : PartnerFunction} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (h : Game.IndistinguishableWithin P.staticRealGame (P.staticIdealGame pf) Within ε)
    (hsched : ∀ adversary, IsOraclePPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    P.StaticallySecureWith pf :=
  Game.IndistinguishableWithin.indistinguishable PolyResource h hsched hneg

/-- Query-bounded concrete static security implies asymptotic `Protocol.StaticallySecureWith`. -/
theorem Protocol.staticallySecureWith_of_queryBounded {P : Protocol} {pf : PartnerFunction}
    (ε : ℕ → ℕ → ℝ≥0)
    (h : Game.IndistinguishableWithin P.staticRealGame (P.staticIdealGame pf)
      Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    P.StaticallySecureWith pf :=
  Game.Indistinguishable.of_queryBounded ε h hneg

/-- Time-and-query-bounded concrete static security implies asymptotic
`Protocol.StaticallySecureWith`. -/
theorem Protocol.staticallySecureWith_of_timeAndQueryBounded {P : Protocol} {pf : PartnerFunction}
    (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (h : Game.IndistinguishableWithin P.staticRealGame (P.staticIdealGame pf)
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    P.StaticallySecureWith pf :=
  Game.Indistinguishable.of_timeAndQueryBounded ε h hneg

/-- General concrete-to-asymptotic bridge for `Protocol.StaticallySecure`. -/
theorem Protocol.staticallySecure_of_indistinguishableWithin {Resource : Type*} {P : Protocol}
    {pf : PartnerFunction} {Within : ℕ → Resource → Adversary → Prop}
    {ε : ℕ → Resource → ℝ≥0} (PolyResource : (ℕ → Resource) → Prop)
    (hpf : ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
      (encProd encUnary encLog) encClassification)
    (h : Game.IndistinguishableWithin P.staticRealGame (P.staticIdealGame pf) Within ε)
    (hsched : ∀ adversary, IsOraclePPT encBool adversary →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) adversary)
    (hneg : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε n (r n))) :
    P.StaticallySecure :=
  ⟨pf, hpf, Protocol.staticallySecureWith_of_indistinguishableWithin PolyResource h hsched hneg⟩

/-- Query-bounded concrete static security implies asymptotic `Protocol.StaticallySecure`. -/
theorem Protocol.staticallySecure_of_queryBounded {P : Protocol} {pf : PartnerFunction}
    (ε : ℕ → ℕ → ℝ≥0)
    (hpf : ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
      (encProd encUnary encLog) encClassification)
    (h : Game.IndistinguishableWithin P.staticRealGame (P.staticIdealGame pf)
      Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    P.StaticallySecure :=
  ⟨pf, hpf, Protocol.staticallySecureWith_of_queryBounded ε h hneg⟩

/-- Time-and-query-bounded concrete static security implies asymptotic
`Protocol.StaticallySecure`. -/
theorem Protocol.staticallySecure_of_timeAndQueryBounded {P : Protocol} {pf : PartnerFunction}
    (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (hpf : ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
      (encProd encUnary encLog) encClassification)
    (h : Game.IndistinguishableWithin P.staticRealGame (P.staticIdealGame pf)
      (Game.WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε n (T n, Q n))) :
    P.StaticallySecure :=
  ⟨pf, hpf, Protocol.staticallySecureWith_of_timeAndQueryBounded ε h hneg⟩

/-! ### General `0`-error theorem when no step terminates with `.finished` -/

/-- When `P.step` never puts `.finished` in its support, every challenger query in Experiment 1
has the exact same output-and-state distribution as in Experiment 0. -/
theorem eval_challenger_of_never_finished (P : Protocol)
    (hfin : ∀ input, ∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished)
    (n : ℕ) (idl : Idealization) (q : Op × List Bool) (s : Challenger) :
    ProbComp.eval (challenger P n (some idl) q s) =
      ProbComp.eval (challenger P n none q s) := by
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest => simp only [challenger_registerHonest]
  | registerCorrupt => simp only [challenger_registerCorrupt]
  | init _ => simp only [challenger_init]
  | deliverTTP => simp only [challenger_deliverTTP]
  | deliver =>
    cases hget : s.instances[(undelimit req).length]? with
    | none =>
      rw [challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget,
        challenger_deliver_of_getElem?_eq_none _ _ _ _ _ hget]
    | some inst =>
      by_cases hlong : P.TooLong n (dropDelimited req)
      · rw [challenger_deliver_of_tooLong _ _ _ _ _ hlong,
          challenger_deliver_of_tooLong _ _ _ _ _ hlong]
      by_cases hrun : inst.phase = .running
      · rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong,
          challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong]
        simp only [ProbComp.eval_bind]
        refine PMF.ext fun x => ?_
        simp only [PMF.bind_apply]
        refine tsum_congr fun out => ?_
        by_cases hmem : out ∈ (ProbComp.eval
            (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state,
              dropDelimited req⟩)).support
        · have hnf := hfin _ out hmem
          simp only [hnf, ↓reduceIte]
        · simp only [PMF.mem_support_iff, not_not] at hmem
          simp only [hmem, zero_mul]
      · rw [challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun,
          challenger_deliver_of_not_running _ _ _ _ _ inst hget hrun]

/-- Any protocol `P` whose `step` never places `.finished` in its support satisfies concrete
`0`-error `Game.IndistinguishableWithin` between `P.staticRealGame` and `P.staticIdealGame pf`
for every partner function `pf` and arbitrary resource predicate `Within`. -/
theorem indistinguishableWithin_of_never_finished {Resource : Type*} (P : Protocol)
    (hfin : ∀ input, ∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished)
    (pf : PartnerFunction) (Within : ℕ → Resource → Adversary → Prop) :
    Game.IndistinguishableWithin P.staticRealGame (P.staticIdealGame pf) Within (fun _ _ => 0) := by
  intro n _ adversary _
  have hrun :
      ProbComp.eval (P.run (some { partner := pf n }) adversary n) =
        ProbComp.eval (P.run none adversary n) := by
    simp only [Protocol.run, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret]
    congr 2 with ttp
    congr 2
    exact congrArg (fun oracle =>
      (OracleComp.interpret (m := StateT Challenger PMF) oracle (adversary n [])).run { ttp })
      (funext fun q => funext fun s => by
        cases q with
        | inl k => rfl
        | inr q => exact eval_challenger_of_never_finished P hfin n _ q s)
  dsimp only [Protocol.staticRealGame, Protocol.staticIdealGame]
  rw [hrun, Game.advantage_self]

/-- Any protocol `P` whose `step` never places `.finished` in its support satisfies asymptotic
`Protocol.StaticallySecure`. -/
theorem staticallySecure_of_never_finished (P : Protocol)
    (hfin : ∀ input, ∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished) :
    P.StaticallySecure :=
  Protocol.staticallySecure_of_queryBounded (pf := fun _ _ => .fresh) (fun _ _ => 0)
    (ComputableInPolyTime.const _)
    (indistinguishableWithin_of_never_finished P hfin _ Game.WithinQueries)
    fun _ _ => negligible_zero

/-! ### Parameterized predictable-key protocol and active finite-query separation -/

/-- Parameterized stateless AKE protocol whose `step` immediately finishes with constant session key
`0^{kl input.parameter}` and own identity as partner. -/
def constKeyAKE (kl : ℕ → ℕ) (hkl : ComputableInPolyTime kl encUnary encUnary) : Protocol where
  keyLength := kl
  ttpInit := fun _ => pure []
  registerHonest := fun input => pure ⟨input.ttp, []⟩
  registerCorrupt := fun input => pure ⟨input.ttp, []⟩
  ttpStep := fun input => pure ⟨input.ttp, []⟩
  step := fun input =>
    pure ⟨[], [], .finished, input.user, List.replicate (kl input.parameter) false⟩
  keyLength_polyTime := hkl
  ttpInit_ppt := by ppt
  registerHonest_ppt := by ppt
  registerCorrupt_ppt := by ppt
  ttpStep_ppt := by ppt
  step_ppt := by ppt
  key_length := fun input out hout _ => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    simp only [List.length_replicate]
  sizeBound := fun _ => 1
  sizeBound_polyTime := by ppt
  registerHonest_ttp_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Nat.le_add_right _ 1
  registerHonest_output_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    simp only [List.length_nil, zero_le]
  registerCorrupt_ttp_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Nat.le_add_right _ 1
  ttpStep_ttp_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Nat.le_add_right _ 1
  step_state_length := fun _ _ hout => by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    simp only [List.length_nil, zero_le]

private def zeroReplyPrefix : List Bool :=
  encDeliverReply ⟨[], .finished, [], none⟩ ++ [true]

private def zeroReplyExpected (kl : ℕ → ℕ) (n : ℕ) : List Bool :=
  zeroReplyPrefix ++ List.replicate (kl n) false

/-- `3`-query active attack against `constKeyAKE kl`: registers honest user `[]`, initializes
instance `0` with `.left`, delivers `[]`, and checks whether the returned session key equals
`0^{kl n}`. -/
def constKeyAttack (kl : ℕ → ℕ) : Adversary := fun n _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query (.registerHonest, [])
  let _ ← List.take 0 <$> ProbOracleComp.query (.init .left, [])
  let reply ← List.take (zeroReplyPrefix.length + kl n + 1) <$>
    ProbOracleComp.query (.deliver, encProd encBits encBits ([], []))
  pure (reply == zeroReplyExpected kl n)

/-- `constKeyAttack kl` is uniformly strict oracle-PPT whenever `kl` is polynomial-time
computable in unary. -/
theorem isOraclePPT_constKeyAttack (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary) :
    IsOraclePPT encBool (constKeyAttack kl) := by
  have := hkl
  ppt [constKeyAttack, zeroReplyExpected]

/-- `constKeyAttack kl` makes at most `3` oracle queries per execution. -/
theorem constKeyAttack_isQueryBounded (kl : ℕ → ℕ) (n : ℕ) (aux : List Bool) :
    (constKeyAttack kl n aux).IsQueryBounded 3 := by
  unfold constKeyAttack
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (1 + (1 + (1 + 0)))
  refine OracleComp.IsCostBounded.bind
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    fun _ => ?_
  refine OracleComp.IsCostBounded.bind
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    fun _ => ?_
  refine OracleComp.IsCostBounded.bind
    ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
    fun _ => ?_
  exact .pure _ 0

private theorem zeroReplyPrefix_append_eq (k : List Bool) :
    zeroReplyPrefix ++ k = encDeliverReply ⟨[], .finished, [], some k⟩ := by
  simp only [zeroReplyPrefix, List.append_assoc, List.singleton_append, encDeliverReply_some]

private theorem zeroReplyExpected_length_add (kl : ℕ → ℕ) (n : ℕ) :
    zeroReplyPrefix.length + kl n + 1 =
      (encDeliverReply ⟨[], .finished, [], some (List.replicate (kl n) false)⟩).length + 1 := by
  rw [← zeroReplyPrefix_append_eq, List.length_append, List.length_replicate]

private theorem uniformList_map_true_le (n : ℕ) (f : List Bool → Bool)
    (huniq : ∀ k₁ k₂, k₁.length = n → k₂.length = n → f k₁ = true → f k₂ = true → k₁ = k₂) :
    (BitString.uniformList n).map f true ≤ (1 : ENNReal) / 2 ^ n := by
  rw [BitString.uniformList_map_apply]
  gcongr
  norm_cast
  exact Finset.card_le_one.mpr fun a ha b hb => List.ofFn_injective (huniq _ _
    (by simp only [List.length_ofFn]) (by simp only [List.length_ofFn])
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)

private theorem eval_constKeyAKE_threeStep (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary)
    (ideal : Option Idealization) (n : ℕ) :
    ProbComp.eval ((constKeyAKE kl hkl).run ideal (constKeyAttack kl) n) =
      (ProbComp.eval (challenger (constKeyAKE kl hkl) n ideal
        (.deliver, encProd encBits encBits ([], []))
        ⟨[], [⟨[], []⟩], [], [⟨[], [], .left, [], .running, [], [], none, none⟩],
          [LogEntry.init 0 .left]⟩)).map
        (fun res =>
          res.1.take (zeroReplyPrefix.length + kl n + 1) == zeroReplyExpected kl n) := by
  unfold constKeyAttack
  simp only [Protocol.run, constKeyAKE, interp_norm, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure]
  dsimp only [StateT.run, OracleComp.sumHandler]
  rw [PMF.pure_bind, challenger_registerHonest]
  have hreg : (⟨[], [], [], [], []⟩ : Challenger).isRegistered [] = false := rfl
  simp only [hreg, Bool.false_eq_true, Protocol.not_tooLong_nil, or_self, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, List.nil_append]
  rw [challenger_init]
  have hfind : (⟨[], [⟨[], []⟩], [], [], []⟩ : Challenger).findHonest [] = some ⟨[], []⟩ := rfl
  simp only [hfind, List.nil_append, List.length_nil, pmf_norm]
  exact (PMF.bind_pure_comp _ _).symm

/-- In Experiment 0, `constKeyAttack kl` outputs `true` with probability `1`. -/
theorem eval_run_none_constKeyAttack (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary) (n : ℕ) :
    ProbComp.eval ((constKeyAKE kl hkl).run none (constKeyAttack kl) n) = PMF.pure true := by
  rw [eval_constKeyAKE_threeStep]
  rw [challenger_deliver_of_running _ _ _ _ _
    ⟨[], [], .left, [], .running, [], [], none, none⟩
    (by rw [undelimit_encProd_encBits]; rfl) rfl
    (by rw [dropDelimited_encProd_encBits]; simp only [Protocol.TooLong, constKeyAKE,
      List.length_nil]; omega)]
  dsimp only [constKeyAKE]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_nil,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, ↓reduceIte,
    zeroReplyExpected, zeroReplyPrefix_append_eq, zeroReplyExpected_length_add,
    List.take_of_length_le (Nat.le_succ _), beq_self_eq_true]

private theorem eval_constKeyAttack_fresh_le (klen : ℕ) :
    ((BitString.uniformList klen).bind fun k => PMF.pure
      ((encDeliverReply ⟨[], .finished, [], some k⟩).take
        ((encDeliverReply ⟨[], .finished, [], some (List.replicate klen false)⟩).length + 1) ==
        encDeliverReply ⟨[], .finished, [], some (List.replicate klen false)⟩)) true ≤
      (1 : ENNReal) / 2 ^ klen := by
  have hmap : ((BitString.uniformList klen).bind fun k => PMF.pure
      ((encDeliverReply ⟨[], .finished, [], some k⟩).take
        ((encDeliverReply ⟨[], .finished, [], some (List.replicate klen false)⟩).length + 1) ==
        encDeliverReply ⟨[], .finished, [], some (List.replicate klen false)⟩)) =
      (BitString.uniformList klen).map fun k =>
        (encDeliverReply ⟨[], .finished, [], some k⟩).take
          ((encDeliverReply
            ⟨[], .finished, [], some (List.replicate klen false)⟩).length + 1) ==
          encDeliverReply ⟨[], .finished, [], some (List.replicate klen false)⟩ :=
    PMF.bind_pure_comp _ _
  rw [hmap]
  apply uniformList_map_true_le
  intro k₁ k₂ hk₁ hk₂ h₁ h₂
  have hle1 : (encDeliverReply ⟨[], .finished, [], some k₁⟩).length ≤
      (encDeliverReply ⟨[], .finished, [], some (List.replicate klen false)⟩).length + 1 := by
    simp only [encDeliverReply_some, List.length_append, List.length_cons, hk₁,
      List.length_replicate]
    omega
  have hle2 : (encDeliverReply ⟨[], .finished, [], some k₂⟩).length ≤
      (encDeliverReply ⟨[], .finished, [], some (List.replicate klen false)⟩).length + 1 := by
    simp only [encDeliverReply_some, List.length_append, List.length_cons, hk₂,
      List.length_replicate]
    omega
  rw [List.take_of_length_le hle1, beq_iff_eq] at h₁
  rw [List.take_of_length_le hle2, beq_iff_eq] at h₂
  have hi₁ := encDeliverReply.injective h₁
  have hi₂ := encDeliverReply.injective h₂
  injection hi₁ with _ _ _ ho₁
  injection hi₂ with _ _ _ ho₂
  exact (Option.some.inj ho₁).trans (Option.some.inj ho₂).symm

/-- In Experiment 1, `constKeyAttack kl` outputs `true` with probability at most `1 / 2 ^ kl n`
for every partner function `pf`. -/
theorem eval_run_some_constKeyAttack_le (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary) (pf : PartnerFunction) (n : ℕ) :
    ProbComp.eval ((constKeyAKE kl hkl).run (some { partner := pf n }) (constKeyAttack kl) n)
        true ≤
      (1 : ENNReal) / 2 ^ kl n := by
  rw [eval_constKeyAKE_threeStep]
  rw [challenger_deliver_of_running _ _ _ _ _
    ⟨[], [], .left, [], .running, [], [], none, none⟩
    (by rw [undelimit_encProd_encBits]; rfl) rfl
    (by rw [dropDelimited_encProd_encBits]; simp only [Protocol.TooLong, constKeyAKE,
      List.length_nil]; omega)]
  dsimp only [constKeyAKE]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_nil,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map,
    ↓reduceIte, List.singleton_append, zeroReplyExpected, zeroReplyPrefix_append_eq,
    zeroReplyExpected_length_add]
  have htake : (encDeliverReply ⟨[], .finished, [], none⟩).take
      ((encDeliverReply ⟨[], .finished, [], some (List.replicate (kl n) false)⟩).length + 1) =
      encDeliverReply ⟨[], .finished, [], none⟩ := by
    apply List.take_of_length_le
    rw [encDeliverReply_some]
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  have hne : encDeliverReply ⟨[], .finished, [], none⟩ ≠
      encDeliverReply ⟨[], .finished, [], some (List.replicate (kl n) false)⟩ :=
    fun h => by injection encDeliverReply.injective h with _ _ _ hopt; cases hopt
  cases hc : pf n [LogEntry.init 0 .left, LogEntry.deliver 0 [] [] .finished] with
  | vulnerable =>
    simp only [effectiveKey, Challenger.isCorrupt, List.contains_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
    rw [htake, beq_false_of_ne hne]
    simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | connected peer =>
    cases peer with
    | zero =>
      simp only [effectiveKey, List.set_cons_zero, List.getElem?_cons_zero, reduceCtorEq,
        and_false, false_and, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
      rw [htake, beq_false_of_ne hne]
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
    | succ k =>
      simp only [effectiveKey, List.set_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
        ProbComp.eval_pure, PMF.pure_bind]
      rw [htake, beq_false_of_ne hne]
      simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]
  | fresh =>
    simp only [effectiveKey, Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
      List.find?_cons_of_pos, beq_self_eq_true, Option.isSome_some, Bool.true_or, ↓reduceIte,
      ProbComp.eval_map, BitString.eval_sampleList]
    rw [PMF.bind_map]
    dsimp only [Function.comp_def, _root_.id]
    exact eval_constKeyAttack_fresh_le (kl n)

/-- `constKeyAttack kl` distinguishes `constKeyAKE kl` with advantage at least
`1 - 2⁻¹ ^ kl n` against every partner function `pf`. -/
theorem staticAdvantage_constKeyAttack_ge (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary) (pf : PartnerFunction) (n : ℕ) :
    1 - (2 : ℝ≥0)⁻¹ ^ kl n ≤ (constKeyAKE kl hkl).staticAdvantage pf (constKeyAttack kl) n := by
  have hreal := eval_run_none_constKeyAttack kl hkl n
  have hideal := eval_run_some_constKeyAttack_le kl hkl pf n
  have hfin : (1 : ENNReal) / 2 ^ kl n ≠ ⊤ := by simp only [one_div, ne_eq, ENNReal.inv_eq_top,
    pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and, not_false_eq_true]
  have hnn : ((1 : ENNReal) / 2 ^ kl n).toNNReal = (2 : ℝ≥0)⁻¹ ^ kl n := by
    simp only [one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat,
      inv_pow]
  have hideal_nn :
      Game.succProbability (ProbComp.eval
        ((constKeyAKE kl hkl).run (some { partner := pf n }) (constKeyAttack kl) n)) ≤
        (2 : ℝ≥0)⁻¹ ^ kl n := by
    rw [Game.succProbability]
    exact (ENNReal.toNNReal_mono hfin hideal).trans_eq hnn
  have hle1 : (2 : ℝ≥0)⁻¹ ^ kl n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [Protocol.staticAdvantage, hreal, Game.advantage, NNReal.nndist_eq]
  refine le_trans ?_ (le_max_left _ _)
  have h1 : Game.succProbability (PMF.pure true) = 1 := by simp only [Game.succProbability,
    PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  rw [h1]
  exact le_tsub_of_add_le_right (calc
    (1 - (2 : ℝ≥0)⁻¹ ^ kl n) +
        Game.succProbability (ProbComp.eval
          ((constKeyAKE kl hkl).run (some { partner := pf n }) (constKeyAttack kl) n))
      ≤ (1 - (2 : ℝ≥0)⁻¹ ^ kl n) + (2 : ℝ≥0)⁻¹ ^ kl n := add_le_add le_rfl hideal_nn
    _ = 1 := tsub_add_cancel_of_le hle1)

/-- **Universal concrete refutation (fixed `pf`):** no `{Within}` admitting `constKeyAttack kl`
can certify `constKeyAKE kl` with concrete error `< 1 - 2⁻¹ ^ kl n`. -/
theorem not_indistinguishableWithin_constKeyAKE {Resource : Type*} (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary) (pf : PartnerFunction)
    {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (constKeyAttack kl)) (hε : ε n r < 1 - (2 : ℝ≥0)⁻¹ ^ kl n) :
    ¬ Game.IndistinguishableWithin (constKeyAKE kl hkl).staticRealGame
      ((constKeyAKE kl hkl).staticIdealGame pf) Within ε := by
  intro hsec
  have hadv := hsec n r (constKeyAttack kl) hA
  exact not_lt_of_ge ((staticAdvantage_constKeyAttack_ge kl hkl pf n).trans hadv) hε

/-- **Universal concrete refutation (existential `pf`):** no `{Within}` admitting
`constKeyAttack kl` admits any polynomial-time partner function achieving
`Game.IndistinguishableWithin` with concrete error `< 1 - 2⁻¹ ^ kl n`. -/
theorem not_exists_indistinguishableWithin_constKeyAKE {Resource : Type*} (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary)
    {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hA : Within n r (constKeyAttack kl)) (hε : ε n r < 1 - (2 : ℝ≥0)⁻¹ ^ kl n) :
    ¬ ∃ pf : PartnerFunction,
      ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
        (encProd encUnary encLog) encClassification ∧
      Game.IndistinguishableWithin (constKeyAKE kl hkl).staticRealGame
        ((constKeyAKE kl hkl).staticIdealGame pf) Within ε := by
  rintro ⟨pf, _, hsec⟩
  exact not_indistinguishableWithin_constKeyAKE kl hkl pf hA hε hsec

/-- Whenever `1 ≤ kl n` for all `n`, `constKeyAKE kl` fails asymptotic
`Protocol.StaticallySecure`. -/
theorem not_staticallySecure_constKeyAKE (kl : ℕ → ℕ)
    (hkl : ComputableInPolyTime kl encUnary encUnary) (hpos : ∀ n, 1 ≤ kl n) :
    ¬ (constKeyAKE kl hkl).StaticallySecure := by
  rintro ⟨pf, _, hsec⟩
  have hneg := hsec (constKeyAttack kl) (isOraclePPT_constKeyAttack kl hkl)
  have hev := (hneg 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hlt := hN N le_rfl
  simp only [pow_zero, one_mul] at hlt
  have hpow : (2 : ℝ≥0)⁻¹ ^ kl N ≤ 2⁻¹ := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (a := (2 : ℝ≥0)⁻¹) (by norm_num) (by norm_num) (hpos N)
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 - (2 : ℝ≥0)⁻¹ ^ kl N := by
    rw [one_div]
    exact le_tsub_of_add_le_right (calc
      (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ ^ kl N ≤ (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ := add_le_add le_rfl hpow
      _ = 1 := by norm_num)
  exact not_lt_of_ge (hhalf.trans (staticAdvantage_constKeyAttack_ge kl hkl pf N)) hlt

end Cslib.Crypto.AKE
