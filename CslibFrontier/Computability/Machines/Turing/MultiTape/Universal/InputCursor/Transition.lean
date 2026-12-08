/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative

/-!
# The cached state of a physical-input universal transition

Between rounds one work word holds the machine description, the simulated configuration with a
constant placeholder for the physical head, and the preceding movement. The live observation
replaces the placeholder with its actual left-end marker before `stepWith` runs.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.InputCursor

/-- The persistent work word of the physical interpreter. -/
structure Cache where
  /-- Machine being interpreted. -/
  desc : Desc
  /-- Simulated state and work tapes, with a placeholder input position. -/
  cfg : SCfg
  /-- The pending physical head movement. -/
  move : SignType

/-- Cached description, local configuration, and pending movement, with standard field framing. -/
enc_structure eCache : Cache where desc : eDesc, cfg : eCfg, move : encSign

/-- The cache frame awaiting its input observation. -/
abbrev eStored := encDelimited eCache

/-- A raw sample tagged false at ordinary input positions and true at the simulated left blank. -/
abbrev Observation := Option ℕ ⊕ Option ℕ

/-- The left-blank tag followed directly by the capped optional unary symbol. -/
abbrev eObservation := encSum eSym eSym

/-- The transition request consists of the cached frame followed by the observation. -/
abbrev Request := Cache × Observation

/-- The assembled input of one transition: the delimited cache, one left-end bit, then the
optional unary token. -/
abbrev eRequest := encProd eCache eObservation

/-- Replace the local head field by zero. -/
def resetHead (c : SCfg) : SCfg := {c with inputPos := 0}

/-- The stored initial configuration does not keep the physical input coordinate. -/
def initCache (d : Desc) : Cache := ⟨d, resetHead (init d), 0⟩

/-- Restore the marker from the physical probe and replace its dummy left-end token by blank. -/
def requestCtx (r : Request) : WCtx :=
  ((r.1.desc, {r.1.cfg with inputPos := if r.2.isLeft then 1 else 0}), r.2.getLeft?.getD none)

/-- Execute a local transition, retain its next state and work tapes, and record the movement
requested by the change of the local marker field. -/
def update (r : Request) : Cache :=
  let ctx := requestCtx r
  let next := (stepWith ctx.desc ctx.cfg ctx.sym).1
  ⟨ctx.desc, resetHead next, markerMove ctx.cfg.inputPos next.inputPos⟩

/-- The stream of delimited unary output words emitted by the partial universal machine. -/
def emit (r : Request) : List Bool :=
  let ctx := requestCtx r
  (stepWith ctx.desc ctx.cfg ctx.sym).2.elim [] fun n => delimit (encUnary n)

open ComputableInSpace

private theorem resetHead_space :
    ComputableInSpace resetHead eCfg eCfg fun c => (eCfg c).length := by
  have hid : ComputableInSpace id eCfg eCfg fun c => (eCfg c).length :=
    of_inO ComputableInDegree.id'.inO_one
  exact eCfg_mk_budget (eCfg_state_budget hid) (budget_const 0) (eCfg_workTapes_budget hid)

private theorem store_cache {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {f : α → Cache}
    (hf : ComputableInSpace f enc eCache S) : ComputableInSpace f enc eStored S :=
  budget_comp_linear (g := id) (of_inO (.of_linear (ComputableInDegree.of_delimit (f := id)
    (encIn := eCache) (encMid := eStored) fun _ => rfl))) hf

/-- Initializing the cached frame from the raw description takes linear work space. -/
theorem initCache_space : ComputableInSpace initCache eDesc eStored fun d => (eDesc d).length := by
  have hd : ComputableInSpace id eDesc eDesc fun d => (eDesc d).length :=
    of_inO ComputableInDegree.id'.inO_one
  have hc := budget_comp_linear resetHead_space ((of_inO init_inO).weaken linear_succ)
  exact store_cache (eCache_mk_budget hd hc (budget_const 0))

private theorem unpack_cache : ComputableInSpace id eStored eCache fun c => (eStored c).length :=
  of_inO (.of_linear (ComputableInDegree.of_undelimit (f := id) fun _ => by simp))

/-- The reader capacity is one more than the description length, on a unary work tape. -/
theorem capacity_space :
    ComputableInSpace (fun c : Cache => descLen c.desc + 1) eStored encUnary
      fun c => (eStored c).length := by
  have hd := eCache_desc_budget unpack_cache
  have hl := budget_comp_linear (of_inO (ComputableInO.lengthUnary.comp_enc eDesc)) hd
  exact budget_comp_linear (of_inO ComputableInO.unarySucc') hl

/-- Recover the pending physical direction from a stored cache. -/
theorem move_space : ComputableInSpace Cache.move eStored encSign fun c => (eStored c).length :=
  eCache_move_budget unpack_cache

/-- The loop runs precisely while the source control state is present. -/
theorem continue_space :
    ComputableInSpace (fun c : Cache => c.cfg.state.isSome) eStored encBool
      fun c => (eStored c).length := by
  exact budget_optionIsSome (eCfg_state_budget (eCache_cfg_budget unpack_cache))

private theorem ctx_space :
    ComputableInSpace requestCtx eRequest eWCtx fun r => (eRequest r).length := by
  have hcache := fst eCache eObservation
  have hc := eCache_cfg_budget hcache
  have hobs := snd eCache eObservation
  have hside := budget_comp_linear
    (of_inO ((ComputableInO.isLeft_deg eSym eSym).inO_one)) hobs
  have hmark := budget_ite hside (budget_const (encB := encNat) 1) (budget_const (encB := encNat) 0)
  have hsym := budget_optionGetD none
    (budget_comp_linear (of_inO (ComputableInO.getLeft? eSym eSym)) hobs)
  exact budget_prod (budget_prod (eCache_desc_budget hcache)
    (eCfg_mk_budget (eCfg_state_budget hc) hmark (eCfg_workTapes_budget hc))) hsym

private theorem result_space :
    ComputableInSpace (fun r : Request =>
      stepWith (requestCtx r).desc (requestCtx r).cfg (requestCtx r).sym)
      eRequest (encProd eCfg eSym) fun r => (eRequest r).length :=
  budget_comp_linear (of_inO stepWith_inO) ctx_space

/-- Updating the state and pending movement takes linear space in the request word. -/
theorem update_space :
    ComputableInSpace update eRequest eStored fun r => (eRequest r).length := by
  have hp := eCfg_inputPos_budget ctx_space.fst'.snd'
  have hn := eCfg_inputPos_budget result_space.fst'
  have hm := budget_ite (budget_natEq hn (budget_natSucc hp)) (budget_const (encB := encSign) 1)
    (budget_ite (budget_natEq (budget_natSucc hn) hp) (budget_const (encB := encSign) (-1))
      (budget_const (encB := encSign) 0))
  exact store_cache ((eCache_mk_budget ctx_space.fst'.fst'
    (budget_comp_linear resetHead_space result_space.fst') hm).of_enc_eq
    (g := update) fun r => by simp [update, markerMove])

/-- Emitting the optional result as a framed unary token takes linear work space. -/
theorem emit_space : ComputableInSpace emit eRequest encBits fun r => (eRequest r).length := by
  have ho := result_space.snd'
  have hframe := budget_comp_linear (of_inO (.of_linear (ComputableInDegree.of_delimit
    (f := fun n => delimit (encUnary n)) (encIn := encUnary) (encMid := encBits) fun _ => rfl)))
    (budget_optionGetD 0 ho)
  exact (budget_ite (budget_optionIsSome ho) hframe (budget_const (encB := encBits) [])).of_enc_eq
    (g := emit) fun r => by
      dsimp only [emit]
      cases (stepWith (requestCtx r).desc (requestCtx r).cfg (requestCtx r).sym).2 <;> rfl

end Turing.MultiTapeTM.Universal.InputCursor
