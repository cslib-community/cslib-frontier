/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.FreeXOR.Simulator
import CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# The CCR reduction for the privacy of Free-XOR garbling

Library infrastructure (no cited result): the word-level CCR reduction `FreeXOR.prvSimReduction` for
`FreeXOR.scheme`, compiled through the shared `GateGadget.RedGadget` of
`CslibFrontier.Crypto.Primitives.Garbling.GateGadget.Reduction` with `numQuery = 8`, together with
its legality, exact logged query count, fixed-oracle run equality, exact advantage equality and
oracle-PPT certificate.

The `prv.sim` advantage of an adversary `B` against the simulator `simWord` of
`FreeXOR.scheme hash`, with the side information `phiXor`, is exactly the circular correlation
robustness advantage of `prvSimReduction hash B`, at every parameter `k` where every valid circuit
`B` can choose has `8 q ≤ 2 ^ k` (`prvSimAdvantage_simWord_eq`).

The reduction runs `B`'s choice of a query `(f, x)`. When `x` has `f.n` bits and `8 q ≤ 2 ^ k`, it
samples `n + q` active `(k + 2)`-bit base labels and walks the gates in order using the plaintext
wire values of `f` on `x`. An XOR gate adds its argument labels and makes no queries. A non-XOR
gate issues 8 CCR queries `((key, true), tweak, bit)` at tweaks `8 g + j` (`j < 8`, matching
`PointPermute.tweak k g (j / 2) (j % 2)`), keeps its fresh coin label as its active output label
(so later queries never depend on earlier oracle replies), and builds its four garbled rows from
the replies. It then hands the assembled view `(F, X, d)` to `B`'s guess. Otherwise (on an invalid
input length or when `8 q > 2 ^ k`), it makes no oracle queries and runs `B`'s guess on `⊥`.

Key-only queries `H'(x, t) = CCR.atLevel hash k (x, false) t` embed into full-label queries via
`CCR.keyOnlyEmbed`, since `(x, true) + (R, true) = (x + R, false)`. Against every fixed full-label
oracle `O`, the word reduction runs the typed reduction `FreeXOR.reduction` of
`CslibFrontier.Crypto.Primitives.Garbling.FreeXOR` on `toCircuit f` (`eval_run_prvSimReduction`).
Thus, by `FreeXOR.realGame_reduction` and `FreeXOR.idealGame_reduction`, its CCR advantage equals
the `prv.sim` advantage (`prvSimAdvantage_simWord_eq`).

## Main definitions

* `Cslib.Crypto.Garbling.FreeXOR.prvSimReduction`: the CCR reduction.

## Main results

* `Cslib.Crypto.Garbling.FreeXOR.isTweakUnique_prvSimReduction`: the reduction is tweak-unique.
* `Cslib.Crypto.Garbling.FreeXOR.exists_of_mem_support_runWith_prvSimReduction`: logged execution
  request count.
* `Cslib.Crypto.Garbling.FreeXOR.eval_run_prvSimReduction`: fixed-oracle agreement with the typed
  reduction.
* `Cslib.Crypto.Garbling.FreeXOR.prvSimAdvantage_simWord_eq`: the `prv.sim` advantage equals the
  reduction's CCR advantage while `8 q ≤ 2 ^ k`.
* `Cslib.Crypto.Garbling.FreeXOR.isOraclePPT_prvSimReduction`: the reduction is oracle PPT.
-/

public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits Probability ConventionalCircuit GateGadget

namespace FreeXOR

/-! ### The word-level reduction -/

section Words

variable (hash : List Bool → List Bool → List Bool)

/-- Pad or truncate a word to `k + 2` bits with trailing `false`, matching
`labelBits (labelOfWord k w)`. -/
private def padLabel (k : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate (k + 2) false).take (k + 2)

/-- Row `i` of a non-XOR gate built from its `RedGateIn` and the 8 oracle replies for that gate. -/
private def redRow (inp : RedGateIn) (rs : List (List Bool)) (i : ℕ) : List Bool :=
  let f₀ := i.testBit 1 ^^ colourWord inp.secParam inp.left
  let f₁ := i.testBit 0 ^^ colourWord inp.secParam inp.right
  let o₀ := if f₀ then padLabel inp.secParam (rs.getD (2 * i) [])
    else keyHashWord hash inp.secParam inp.left (PointPermute.tweak inp.secParam inp.gate i 0)
  let o₁ := if f₁ then padLabel inp.secParam (rs.getD (2 * i + 1) [])
    else keyHashWord hash inp.secParam inp.right (PointPermute.tweak inp.secParam inp.gate i 1)
  List.zipWith xor inp.gateCoin (List.zipWith xor o₀ o₁)

/-- Per-gate CCR reduction gadget for Free-XOR garbling (`8` queries per non-XOR gate, two per
row, with active output label read directly from `gateCoin`). -/
private def redGadget : RedGadget (gadget hash) where
  numQuery := 8
  queryLabel inp j :=
    (if j % 2 = 0 then inp.left else inp.right).take (inp.secParam + 1) ++ [true]
  queryBit inp j :=
    let i := j / 2
    let f₀ := i.testBit 1 ^^ colourWord inp.secParam inp.left
    let f₁ := i.testBit 0 ^^ colourWord inp.secParam inp.right
    let rbit := inp.outVal ^^ inp.table.getD
      ((if f₀ ^^ inp.leftVal then 2 else 0) + (if f₁ ^^ inp.rightVal then 1 else 0)) false
    (if j % 2 = 0 then f₀ else !f₀ && f₁) && rbit
  outLabel inp _ := inp.gateCoin
  outBlock inp rs := ((List.range 4).map (redRow hash inp rs)).flatten
  length_outLabel_le _ _ hc := hc
  length_outBlock_le inp rs hc := by
    have hrow (i : ℕ) : (redRow hash inp rs i).length ≤ inp.secParam + 2 :=
      (List.length_zipWith ..).trans_le ((min_le_left _ _).trans hc)
    have h₀ := hrow 0
    have h₁ := hrow 1
    have h₂ := hrow 2
    have h₃ := hrow 3
    simp only [gadget, List.map_range_eq_ofFn, List.ofFn_succ, List.ofFn_zero,
      List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
      Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
    omega

/-- Library construction (no cited definition): **The CCR reduction** for a `prv.sim` adversary `B`
against Free-XOR garbling, at parameter `k`. Runs `B`'s choice of `(f, x)`. When `x` has `f.n` bits
and `8 q ≤ 2 ^ k`, it runs the typed reduction `FreeXOR.reduction` on `toCircuit f` through
`CCR.codec k` via `CCR.keyOnlyEmbed`; otherwise it makes no queries and runs `B`'s guess on `⊥`. -/
noncomputable def prvSimReduction {σ : Type}
    (B : ℕ → PrvSimAdversary ValidCircuit σ) : OracleDistinguisher :=
  fun k _ => do
    let (query, state) ← ProbOracleComp.sample ((B k).choose ())
    if query.input.length = query.fn.val.n ∧ 8 * query.fn.val.q ≤ 2 ^ k then
      ProbOracleComp.simulate
        (fun q => labelOfWord k <$>
          ProbOracleComp.query ((CCR.codec k).encodeQuery (CCR.keyOnlyEmbed _ _ q)))
        (FreeXOR.reduction (toCircuit query.fn) fullInterpretation
          (fun key t => CCR.atLevel hash k (key, false) t)
          (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k)
          (BitString.ofList query.fn.val.n query.input)
          (fun V => (B k).guess state (some (viewWord k _ (freeCircuit query.fn) V))))
    else ProbOracleComp.sample ((B k).guess state none)

private theorem slotTweak_injective (k : ℕ) (f : ValidCircuit) (hk : 8 * f.val.q ≤ 2 ^ k) :
    Function.Injective (slotTweak (toCircuit f).topology (freeCircuit f) k) := by
  rintro ⟨⟨⟨g, hg⟩, r⟩, s⟩ ⟨⟨⟨g', hg'⟩, r'⟩, s'⟩ h
  have hinj := @PointPermute.slotTweak_injective k f hk ⟨⟨g, r⟩, s⟩ ⟨⟨g', r'⟩, s'⟩ h
  obtain rfl : g = g' := congrArg (·.1.1) hinj
  cases hinj
  rfl

/-- Library infrastructure (no cited result): **Legality of the reduction.** At every level `k`
and for every `prv.sim` adversary `B`, the adapted reduction asks each `k`-bit tweak at most once on
every execution path. -/
theorem isTweakUnique_prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k : ℕ) :
    CCR.IsTweakUnique ((CCR.codec k).adapt (prvSimReduction hash B k [])) := by
  intro t
  rw [prvSimReduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample]
  refine ProbOracleComp.isCostBounded_sample_bind fun ⟨query, state⟩ => ?_
  dsimp only
  by_cases hguard : query.input.length = query.fn.val.n ∧ 8 * query.fn.val.q ≤ 2 ^ k
  · rw [ite_eq_left hguard, adapt_simulate_embed (CCR.codec k) (CCR.keyOnlyEmbed _ _)
      (labelOfWord k) (fun _ => labelOfWord_labelBits)]
    exact ProbOracleComp.isCostBounded_simulate
      (fun q => ProbOracleComp.isCostBounded_query _ (CCR.keyOnlyEmbed _ _ q))
      (FreeXOR.isTweakUnique_reduction (toCircuit query.fn) fullInterpretation
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k)
        (BitString.ofList query.fn.val.n query.input)
        (fun V => (B k).guess state (some (viewWord k _ (freeCircuit query.fn) V)))
        (slotTweak_injective k query.fn hguard.2) t)
  · rw [ite_eq_right hguard, OracleCodec.adapt_sample]
    exact (ProbOracleComp.isCostBounded_sample _ _).mono (Nat.zero_le _)

end Words

/-! ### Against a fixed oracle -/

section Run

private noncomputable def wireEquiv (f : ValidCircuit) :
    Wire f.val.n (toCircuit f).size ≃ Fin (f.val.n + f.val.q) :=
  (Wire.equivFin f.val.n (toCircuit f).size).trans (finCongr (by rw [size_toCircuit]))

private theorem flipped_eq_xor {k : ℕ} (f : ValidCircuit)
    (A : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (g : Fin (toCircuit f).size) (hg : freeCircuit f g = false) (i : ℕ) (s : Fin 2) :
    flipped A (garbledRowOf (toCircuit f).topology g hg i)
        (Fin.cast (arity_topology_toCircuit f g).symm s) =
      (i.testBit (1 - s.val) ^^ (A ((toCircuit f).topology.wires g
        (Fin.cast (arity_topology_toCircuit f g).symm s))).2) := by
  simp [flipped, garbledRowOf, arity_topology_toCircuit f g, Bool.add_eq_xor]

private theorem isFirst_two {a : ℕ} (ha : a = 2) (p : Fin a → Bool) (s : Fin 2) :
    isFirst p (Fin.cast ha.symm s) =
      if s.val = 0 then p (Fin.cast ha.symm 0)
      else !p (Fin.cast ha.symm 0) && p (Fin.cast ha.symm 1) := by
  subst ha
  fin_cases s
  · simp [isFirst]
  · simp only [isFirst, Fin.cast_refl, id_eq, Fin.mk_one, one_ne_zero, ↓reduceIte,
      Fin.forall_fin_two, Fin.zero_lt_one, lt_self_iff_false, forall_true_left, IsEmpty.forall_iff,
      and_true, Bool.decide_eq_false, Bool.and_comm]

private theorem redRow_eq_reductionTable (hash : List Bool → List Bool → List Bool) {k : ℕ}
    (f : ValidCircuit) (g : Fin (toCircuit f).size) (hg : freeCircuit f g = false)
    (A : Wire f.val.n (toCircuit f).size → BitString (k + 1) × Bool)
    (O' : GarbledSlot (toCircuit f).topology (freeCircuit f) → BitString (k + 1) × Bool)
    (va vb vg : Bool) (tt : List Bool) (rs : List (List Bool))
    (hO' : ∀ (i : Fin 4) (s : Fin 2),
      O' ⟨garbledRowOf (toCircuit f).topology g hg i.val,
          Fin.cast (arity_topology_toCircuit f g).symm s⟩ =
        labelOfWord k (rs.getD (2 * i.val + s.val) []))
    (i : Fin 4) :
    let har := arity_topology_toCircuit f g
    let w₀ := (toCircuit f).topology.wires g (Fin.cast har.symm 0)
    let w₁ := (toCircuit f).topology.wires g (Fin.cast har.symm 1)
    let inp : RedGateIn :=
      ⟨k, g.val, labelBits (A w₀), labelBits (A w₁), va, vb, vg, tt, labelBits (A (.gate g))⟩
    redRow hash inp rs i.val =
      labelBits (reductionTable (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit f).topology (freeCircuit f) k) A O'
        (garbledRowOf (toCircuit f).topology g hg i.val)) := by
  intro har w₀ w₁ inp
  let r := garbledRowOf (toCircuit f).topology g hg i.val
  let w (s : Fin 2) := (toCircuit f).topology.wires g (Fin.cast har.symm s)
  have hside (s : Fin 2) :
      (if (i.val.testBit (1 - s.val) ^^ (A (w s)).2) = true then
          padLabel k (rs.getD (2 * i.val + s.val) [])
        else keyHashWord hash k (labelBits (A (w s))) (PointPermute.tweak k g i s)) =
      labelBits (if flipped A r (Fin.cast har.symm s) = true then O' ⟨r, Fin.cast har.symm s⟩
        else CCR.atLevel hash k ((A (w s)).1, false)
          (slotTweak (toCircuit f).topology (freeCircuit f) k ⟨r, Fin.cast har.symm s⟩)) := by
    rw [apply_ite labelBits]
    refine ite_congr (congrArg (· = true) (flipped_eq_xor f A g hg i s).symm) (fun _ => ?_)
      fun _ => ((labelBits_atLevel_key ..).trans (congrArg _
        (ofFn_slotTweak_garbledRowOf f k g hg i.isLt (Fin.cast har.symm s)))).symm
    rw [hO' i s, labelBits_labelOfWord_eq_take]
    rfl
  rw [reductionTable]
  change redRow hash inp rs i.val =
    labelBits (A (.gate g) + ∑ a : Fin ((toCircuit f).topology.arity g), _)
  rw [labelBits_add, ← Fin.sum_congr' _ har.symm, Fin.sum_univ_two, labelBits_add]
  simp only [redRow, inp, colourWord_labelBits]
  exact congrArg (List.zipWith xor _) (congrArg₂ (List.zipWith xor) (hside 0) (hside 1))

private theorem runWith_tabulate_append {P Query R State : Type} [DecidableEq P] [Zero R]
    (oracle : Query → StateT State PMF R) (q : P → Query) (l₁ l₂ : List P) :
    ∀ s : State,
      ProbOracleComp.runWith oracle (ProbOracleComp.tabulate q (l₁ ++ l₂)) s =
        (ProbOracleComp.runWith oracle (ProbOracleComp.tabulate q l₁) s).bind fun p₁ =>
          (ProbOracleComp.runWith oracle (ProbOracleComp.tabulate q l₂) p₁.2).map fun p₂ =>
            (fun x => if x ∈ l₁ then p₁.1 x else p₂.1 x, p₂.2) := by
  induction l₁ with
  | nil =>
    intro s
    simp only [List.nil_append, ProbOracleComp.tabulate, ProbOracleComp.runWith_pure,
      PMF.pure_bind, List.not_mem_nil, ↓reduceIte]
    exact (PMF.map_id _).symm
  | cons a l₁ ih =>
    intro s
    simp only [List.cons_append, ProbOracleComp.tabulate, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨v, s₁⟩ _ => ?_
    rw [ih s₁, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨t₁, s₂⟩ _ => ?_
    simp only [PMF.bind_map, Function.comp_def]
    refine congrArg (fun fn => PMF.map fn _)
      (funext fun ⟨t₂, s₃⟩ => Prod.ext (funext fun x => ?_) rfl)
    by_cases hxa : x = a
    · subst hxa
      simp
    · simp [hxa]

private theorem flatMap_two_length {α β : Type} (f : α → List β) (l : List α)
    (hf : ∀ a ∈ l, (f a).length = 2) :
    (l.flatMap f).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a List.mem_cons_self, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    omega

private theorem getElem_flatMap_two {α β : Type} (f : α → List β) (l : List α)
    (hf : ∀ a ∈ l, (f a).length = 2) (idx : ℕ) (hidx : idx < (l.flatMap f).length) :
    (l.flatMap f)[idx] =
      (f (l[idx / 2]'(Nat.div_lt_of_lt_mul (by rwa [← flatMap_two_length f l hf]))))[idx % 2]'(by
        rw [hf _ (List.getElem_mem _)]; omega) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a l ih =>
    have ha : (f a).length = 2 := hf a List.mem_cons_self
    have hl : ∀ x ∈ l, (f x).length = 2 := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons]
    by_cases hlt : idx < (f a).length
    · rw [List.getElem_append_left hlt]
      have hlt2 : idx < 2 := ha ▸ hlt
      have hdiv0 : idx / 2 = 0 := Nat.div_eq_of_lt hlt2
      have hmod : idx % 2 = idx := Nat.mod_eq_of_lt hlt2
      simp only [hdiv0, List.getElem_cons_zero, hmod]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hsub : idx - (f a).length < (l.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append] at hidx
        omega
      rw [ih hl (idx - (f a).length) hsub]
      have hdiv : idx / 2 = (idx - (f a).length) / 2 + 1 := by omega
      have hmod : idx % 2 = (idx - (f a).length) % 2 := by omega
      simp only [hdiv, List.getElem_cons_succ, hmod]

private theorem runWith_buildView_eq {State : Type} (hash : List Bool → List Bool → List Bool)
    {k : ℕ} (f : ValidCircuit) {x : List Bool} (hx : x.length = f.val.n) (coins : List Bool)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (s₀ : State) :
    let C := toCircuit f
    let A := propagate C.topology (freeCircuit f) (simBaseLabels k coins)
    ProbOracleComp.runWith oracle ((redGadget hash).buildView k f.val x coins) s₀ =
      (ProbOracleComp.runWith
          (fun q s' => (oracle ((CCR.codec k).encodeQuery (CCR.keyOnlyEmbed _ _ q)) s').map
            fun p => (labelOfWord k p.1, p.2))
          (ProbOracleComp.tabulate
            (reductionQuery C fullInterpretation (slotTweak C.topology (freeCircuit f) k)
              (BitString.ofList f.val.n x) A)
            (garbledSlotEnum C.topology (freeCircuit f))) s₀).map
        fun p => (viewWord k C.topology (freeCircuit f)
          (FreeXOR.reductionView C.topology (fun key t => CCR.atLevel hash k (key, false) t)
            (slotTweak C.topology (freeCircuit f) k)
            (C.eval fullInterpretation (BitString.ofList f.val.n x)) A p.1), p.2) := by
  intro C A
  let x' := BitString.ofList f.val.n x
  let qFn := reductionQuery C fullInterpretation (slotTweak C.topology (freeCircuit f) k) x' A
  have hfeq (g : Fin C.size) : (gadget hash).isFreeTable
      (truthTable (f.val.G (g.cast (size_toCircuit f)))) = freeCircuit f g := isXorTable_eq _
  have har (g : Fin C.size) := arity_topology_toCircuit f g
  let gateBlock (g : Fin C.size) : List (GarbledSlot C.topology (freeCircuit f)) :=
    if hg : freeCircuit f g = false then
      (List.range (2 ^ C.topology.arity g)).flatMap fun i =>
        (List.finRange (C.topology.arity g)).map fun a =>
          ⟨⟨⟨g, hg⟩, fun b => i.testBit (C.topology.arity g - 1 - b.val)⟩, a⟩
    else []
  let enumUpTo (s : ℕ) : List (GarbledSlot C.topology (freeCircuit f)) :=
    ((List.finRange C.size).take s).flatMap gateBlock
  have henum_eq : enumUpTo C.size = garbledSlotEnum C.topology (freeCircuit f) := by
    simp [enumUpTo, garbledSlotEnum, gateBlock, List.take_of_length_le]
  have hmem_enumUpTo_lt {s : ℕ} {p : GarbledSlot C.topology (freeCircuit f)}
      (hp : p ∈ enumUpTo s) : p.fst.fst.val.val < s := by
    simp only [enumUpTo, List.mem_flatMap] at hp
    obtain ⟨g, hgmem, hpg⟩ := hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgmem
    simp only [List.length_take, List.length_finRange, lt_min_iff] at hi
    dsimp only [gateBlock] at hpg
    split_ifs at hpg with hfr
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_finRange, true_and] at hpg
      obtain ⟨_, _, _, rfl⟩ := hpg
      simpa [List.getElem_take] using hi.1
    · simp at hpg
  have hmem_enumUpTo_of_lt {s : ℕ} (hs : s ≤ C.size)
      (p : GarbledSlot C.topology (freeCircuit f)) (hp : p.fst.fst.val.val < s) :
      p ∈ enumUpTo s := by
    rcases p with ⟨⟨⟨g, hg⟩, ρ⟩, a⟩
    refine List.mem_flatMap.mpr ⟨g,
      List.mem_iff_getElem.mpr ⟨g.val, by simp [hp, g.isLt], by simp⟩, ?_⟩
    simp only [gateBlock, hg, ↓reduceDIte, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_finRange, true_and]
    refine ⟨PointPermute.rowIndex ρ, ?_, a, ?_⟩
    · exact (PointPermute.rowIndex_lt_four (har g) ρ).trans_eq (congrArg (2 ^ ·) (har g).symm)
    · congr 2
      exact PointPermute.testBit_rowIndex_of_eq_two (har g) ρ
  let blk (O' : GarbledSlot C.topology (freeCircuit f) → BitString (k + 1) × Bool)
      (g : Fin C.size) : List Bool :=
    if hg : freeCircuit f g = false then
      (List.ofFn fun i : Fin 4 =>
        labelBits (reductionTable (fun key t => CCR.atLevel hash k (key, false) t)
          (slotTweak C.topology (freeCircuit f) k) A O'
          (garbledRowOf C.topology g hg i))).flatten
    else []
  have hblk_lt {g g' : Fin C.size} (hg' : g'.val < g.val)
      (t₁ t₂ : GarbledSlot C.topology (freeCircuit f) → BitString (k + 1) × Bool) :
      blk (fun p => if p ∈ enumUpTo g.val then t₁ p else t₂ p) g' = blk t₁ g' := by
    simp only [blk]
    split_ifs with hfg'
    · refine congrArg (List.flatten ∘ List.ofFn) (funext fun i => congrArg labelBits
        (congrArg (A (.gate g') + ·) (Finset.sum_congr rfl fun a _ => ?_)))
      have hmem : (⟨garbledRowOf C.topology g' hfg' i.val, a⟩ :
          GarbledSlot C.topology (freeCircuit f)) ∈ enumUpTo g.val :=
        hmem_enumUpTo_of_lt g.isLt.le _ hg'
      simp [hmem]
    · rfl
  let typedLoop (s : ℕ) :
      ProbOracleComp (fun _ : CCR.Query (BitString (k + 1)) (BitString k) =>
        BitString (k + 1) × Bool)
        (GarbledSlot C.topology (freeCircuit f) → BitString (k + 1) × Bool) :=
    ProbOracleComp.tabulate qFn (enumUpTo s)
  let typedStep (g : Fin C.size)
      (t₁ : GarbledSlot C.topology (freeCircuit f) → BitString (k + 1) × Bool) :=
    (fun t₂ p => if p ∈ enumUpTo g.val then t₁ p else t₂ p) <$>
      ProbOracleComp.tabulate qFn (gateBlock g)
  rw [← henum_eq]
  rw [(redGadget hash).runWith_buildView (P := GarbledSlot C.topology (freeCircuit f)) f
    (size_toCircuit f) x coins (CCR.keyOnlyEmbed _ _) oracle
    (leftW := fun g => C.topology.wires g (Fin.cast (har g).symm 0))
    (rightW := fun g => C.topology.wires g (Fin.cast (har g).symm 1))
    (trace := C.program.trace fullInterpretation x')
    typedLoop typedStep 0 (fun _ => A) blk
    (fun g => by simpa using PointPermute.toNat_wires_toCircuit f g (Fin.cast (har g).symm 0))
    (fun g => by simpa using PointPermute.toNat_wires_toCircuit f g (Fin.cast (har g).symm 1))
    (toNat_outputs_toCircuit f) (fun w => by rw [trace_toCircuit, BitString.ofFn_ofList hx])
    (fun _ i => propagate_input C.isOrdered_topology (freeCircuit f) (simBaseLabels k coins) i)
    (fun s => by simp [typedLoop, enumUpTo, ProbOracleComp.tabulate])
    (fun g s => by
      have happ : enumUpTo (g.val + 1) = enumUpTo g.val ++ gateBlock g := by
        simp only [enumUpTo, List.take_add_one,
          List.getElem?_eq_getElem (by simp [C, g.isLt] : g.val < (List.finRange C.size).length),
          List.getElem_finRange, Option.toList_some, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        congr 2
      simp only [typedLoop, typedStep, happ, runWith_tabulate_append, ProbOracleComp.runWith_map]
      rfl)
    (fun g t hfr => by
      have hfg : freeCircuit f g = true := hfeq g ▸ hfr
      have hgb : gateBlock g = [] := by simp [gateBlock, hfg]
      refine ⟨fun p => if p ∈ enumUpTo g.val then t p else 0,
        fun s => by simp [typedStep, hgb, ProbOracleComp.tabulate],
        fun _ _ => rfl, fun g' hg' => hblk_lt hg' t 0,
        (propagate_gate_of_free C.isOrdered_topology _ hfg).trans
          (by rw [← Fin.sum_congr' _ (har g).symm, Fin.sum_univ_two])⟩)
    (fun g t hfr => by
      rw [hfeq] at hfr
      have hcoin : BitString.listRow (k + 2) (f.val.n + g) coins = labelBits (A (.gate g)) := by
        simp [A, propagate_gate_of_not_free C.isOrdered_topology _ hfr, simBaseLabels,
          labelBits_labelOfWord (BitString.length_listRow _ _ _)]
      let rowBlock (i : ℕ) : List (GarbledSlot C.topology (freeCircuit f)) :=
        (List.finRange (C.topology.arity g)).map fun a =>
          ⟨⟨⟨g, hfr⟩, fun b => i.testBit (C.topology.arity g - 1 - b.val)⟩, a⟩
      have hrowLen (i : ℕ) : (rowBlock i).length = 2 := by simp [rowBlock, C, har g]
      have hgb_eq : gateBlock g = (List.range (2 ^ C.topology.arity g)).flatMap rowBlock := by
        simp [gateBlock, hfr, rowBlock]
      have hgb_len : (gateBlock g).length = 8 := by
        rw [hgb_eq, flatMap_two_length rowBlock _ (fun i _ => hrowLen i), List.length_range, har g]
        rfl
      have hgb_get : ∀ (j : ℕ) (hj : j < (gateBlock g).length),
          (gateBlock g)[j] = ⟨garbledRowOf C.topology g hfr (j / 2),
            Fin.cast (har g).symm ⟨j % 2, Nat.mod_lt _ (by decide)⟩⟩ := by
        intro j hj
        simp only [hgb_eq, getElem_flatMap_two rowBlock _ (fun i _ => hrowLen i),
          rowBlock, List.getElem_map, List.getElem_range, List.getElem_finRange]
        rfl
      have hgb_nodup : (gateBlock g).Nodup :=
        List.nodup_iff_injective_getElem.mpr fun j₁ j₂ heq => Fin.ext (by
          have hlt1 : j₁.val < 8 := hgb_len ▸ j₁.isLt
          have hlt2 : j₂.val < 8 := hgb_len ▸ j₂.isLt
          dsimp only at heq
          rw [hgb_get j₁.val j₁.isLt, hgb_get j₂.val j₂.isLt] at heq
          have hmod : j₁.val % 2 = j₂.val % 2 :=
            congrArg (fun p : GarbledSlot C.topology (freeCircuit f) => p.2.val) heq
          have hdiv : j₁.val / 2 = j₂.val / 2 := by
            have := congrArg (fun p : GarbledSlot C.topology (freeCircuit f) =>
              PointPermute.rowIndex p.1.2) heq
            simpa only [garbledRowOf, C, PointPermute.rowIndex_testBit_of_eq_two (har g)
              (by omega : j₁.val / 2 < 4), PointPermute.rowIndex_testBit_of_eq_two (har g)
              (by omega : j₂.val / 2 < 4)] using this
          omega)
      let upd (tbl : GarbledSlot C.topology (freeCircuit f) → BitString (k + 1) × Bool) :
          GarbledSlot C.topology (freeCircuit f) → BitString (k + 1) × Bool :=
        fun p => if p ∈ enumUpTo g.val then t p else tbl p
      refine ⟨gateBlock g, qFn, upd, hgb_nodup, hgb_len,
        fun s => by simp only [typedStep, ProbOracleComp.runWith_map]; rfl,
        fun j hj => ?_, fun rs => ?_, fun tbl => ?_⟩
      · have hj8 : j < 8 := hgb_len ▸ hj
        rw [hgb_get j hj]
        refine ⟨?_, ?_, ?_⟩
        · rcases Nat.mod_two_eq_zero_or_one j with hs | hs <;>
          · simp only [redGadget, hs, one_ne_zero, ↓reduceIte, take_labelBits, CCR.keyOnlyEmbed,
              Function.Embedding.coeFn_mk, qFn, reductionQuery]
            rw [labelBits_apply]
            rfl
        · refine ((ofFn_slotTweak_garbledRowOf f k g hfr (by omega : j / 2 < 4) _).trans ?_).symm
          simp only [PointPermute.tweak, redGadget, Fin.cast]
          exact congrArg (BitString.lowBits k) (by omega)
        · have hf₀ := flipped_eq_xor f A g hfr (j / 2) 0
          have hf₁ := flipped_eq_xor f A g hfr (j / 2) 1
          simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self] at hf₀ hf₁
          simp only [redGadget, colourWord_labelBits, getD_truthTable, CCR.keyOnlyEmbed,
            Function.Embedding.coeFn_mk, qFn, reductionQuery, C]
          rw [← hf₀, ← hf₁]
          refine congrArg₂ and (isFirst_two (har g) _ ⟨j % 2, Nat.mod_lt _ (by decide)⟩).symm ?_
          dsimp only [rowBit, GarbledRow.gate, garbledRowOf]
          erw [fullInterpretation_lines_toCircuit f g]
          rfl
      · dsimp only
        refine ⟨by simp [redGadget, gadget, hcoin], ?_⟩
        simp only [redGadget, gadget, ↓reduceIte, hcoin, List.map_range_eq_ofFn, blk, hfr,
          ↓reduceDIte]
        refine congrArg (List.flatten ∘ List.ofFn) (funext fun i =>
          redRow_eq_reductionTable hash f g hfr A _ _ _ _ _ rs (fun i' s' => ?_) i)
        let slot : GarbledSlot C.topology (freeCircuit f) :=
          ⟨garbledRowOf C.topology g hfr i'.val, Fin.cast (har g).symm s'⟩
        have hjlt : 2 * i'.val + s'.val < (gateBlock g).length := by rw [hgb_len]; omega
        have hp_eq : (gateBlock g)[2 * i'.val + s'.val] = slot := by
          rw [hgb_get _ hjlt]
          refine Sigma.ext (congrArg (garbledRowOf C.topology g hfr) (by omega))
            (heq_of_eq (Fin.ext (by
              have hmod : (2 * i'.val + s'.val) % 2 = s'.val := by omega
              simp only [hmod]
              rfl)))
        have hnot : slot ∉ enumUpTo g.val := fun hmem =>
          Nat.lt_irrefl g.val (hmem_enumUpTo_lt hmem)
        have hmem : slot ∈ gateBlock g := hp_eq ▸ List.getElem_mem hjlt
        have hidx : (gateBlock g).idxOf slot = 2 * i'.val + s'.val := by
          rw [← hp_eq, hgb_nodup.idxOf_getElem]
        dsimp only [C, slot] at hnot hmem hidx
        simp only [upd, hnot, ↓reduceIte, hmem, hidx]
      · exact ⟨fun _ _ => rfl, fun g' hg' => hblk_lt hg' t tbl⟩) s₀]
  refine congrArg (fun fn => PMF.map fn _) (funext fun ⟨O', s⟩ => Prod.ext ?_ rfl)
  simp only [viewWord, FreeXOR.reductionView, encodeFn, PrvView.mk.injEq, true_and]
  refine ⟨congrArg (fun b => PointPermute.encFn (_, b))
    (congrArg (List.flatten ∘ List.ofFn) (funext fun g => ?_)), rfl⟩
  rw [encodeGate_toCircuit, hfeq]
  by_cases hg : freeCircuit f g = false <;>
    simp [gadget, blk, hg, C, show isXorGate f.val _ = freeCircuit f g from rfl]

private theorem runWith_prvSimReductionWord_eq {σ State : Type}
    (hash : List Bool → List Bool → List Bool) (B : ℕ → PrvSimAdversary ValidCircuit σ)
    (k : ℕ) (aux : List Bool) (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) :
    ProbOracleComp.runWith oracle ((redGadget hash).prvSimReduction Subtype.val B k aux) s =
      ProbOracleComp.runWith oracle (prvSimReduction hash B k aux) s := by
  simp only [RedGadget.prvSimReduction, prvSimReduction, ProbOracleComp.runWith_sample_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨query, state⟩ _ => ?_
  dsimp only
  rw [show (redGadget hash).numQuery = 8 from rfl]
  by_cases hguard : query.input.length = query.fn.val.n ∧ 8 * query.fn.val.q ≤ 2 ^ k
  · rw [ite_eq_left hguard, ite_eq_left hguard, ProbOracleComp.runWith_simulate,
      show (gadget hash).hasGateCoin = true from rfl]
    simp only [FreeXOR.reduction, ↓reduceIte, ProbOracleComp.runWith_sample_bind,
      BitString.eval_sampleList, ProbComp.eval_uniform]
    have hdec : (fun q => ProbOracleComp.runWith oracle
        (labelOfWord k <$>
          ProbOracleComp.query ((CCR.codec k).encodeQuery (CCR.keyOnlyEmbed _ _ q)))) =
        fun q s' => (oracle ((CCR.codec k).encodeQuery (CCR.keyOnlyEmbed _ _ q)) s').map
          fun p => (labelOfWord k p.1, p.2) := by
      funext q s'
      rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rfl
    rw [← uniformList_map_labelOfWord_equiv (wireEquiv query.fn) k, PMF.bind_map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
    simp only [Function.comp_def, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, hdec]
    rw [runWith_buildView_eq hash query.fn hguard.1 coins oracle s, PMF.bind_map]
    rfl
  · rw [ite_eq_right hguard, ite_eq_right hguard]

variable (hash : List Bool → List Bool → List Bool) in
/-- Library infrastructure (no cited result): on any logged execution of
`prvSimReduction hash B k []` against a stateful function oracle, the adversary's choice `(q, st)`
determines the request trace length: `8` requests per non-XOR gate of `q.fn` when `q` is valid and
`8 * q.fn.val.q ≤ 2 ^ k`, and `0` otherwise. -/
theorem exists_of_mem_support_runWith_prvSimReduction {σ State : Type}
    (B : ℕ → PrvSimAdversary ValidCircuit σ) (k : ℕ)
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) {s s' : State} {result : Bool}
    {transcript : OracleComp.Transcript fun _ : Unit × List Bool => List Bool}
    (hmem : (result, s', transcript) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (prvSimReduction hash B k []) (s, [])).support) :
    ∃ q st, (q, st) ∈ (ProbComp.eval ((B k).choose ())).support ∧
      transcript.length =
        if q.input.length = q.fn.val.n ∧ 8 * q.fn.val.q ≤ 2 ^ k then
          8 * (phiXor.phi q.fn).free.count false
        else 0 := by
  rw [← runWith_prvSimReductionWord_eq] at hmem
  obtain ⟨q, st, hq, hlen⟩ :=
    (redGadget hash).exists_of_mem_support_runWith_prvSimReduction Subtype.val B k oracle hmem
  refine ⟨q, st, hq, ?_⟩
  simpa only [redGadget, gadget, truthTable, isXorTable_eq, phiXor, isXorGate] using hlen

variable (hash : List Bool → List Bool → List Bool) in
/-- Library infrastructure (no cited result): **The word reduction runs the typed reduction.**
Against every fixed full-label oracle `O`, the reduction for `B` at parameter `k` runs `B`'s choice
of `(f, x)`. When `x` has `f.n` bits and `8 q ≤ 2 ^ k`, it runs the typed reduction
`FreeXOR.reduction` on `toCircuit f` with key-only queries lifted via `CCR.keyOnlyEmbed` and `B`'s
guess on the view words; otherwise it runs `B`'s guess on `⊥`. -/
theorem eval_run_prvSimReduction {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ) (k : ℕ)
    (O : CCR.Query (BitString (k + 1) × Bool) (BitString k) → BitString (k + 1) × Bool) :
    ProbComp.eval (((CCR.codec k).adapt (prvSimReduction hash B k [])).run
        fun q => pure (O q)) =
      (ProbComp.eval ((B k).choose ())).bind fun (query, state) =>
        if query.input.length = query.fn.val.n ∧ 8 * query.fn.val.q ≤ 2 ^ k then
          ProbComp.eval ((FreeXOR.reduction (toCircuit query.fn) fullInterpretation
            (fun key t => CCR.atLevel hash k (key, false) t)
            (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k)
            (BitString.ofList query.fn.val.n query.input)
            (fun V => (B k).guess state
              (some (viewWord k _ (freeCircuit query.fn) V)))).run
              fun q => pure (O (CCR.keyOnlyEmbed _ _ q)))
        else ProbComp.eval ((B k).guess state none) := by
  simp only [prvSimReduction, OracleCodec.adapt_bind, OracleCodec.adapt_sample,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  refine congrArg _ (funext fun ⟨query, state⟩ => ?_)
  dsimp only
  split_ifs
  · simp only [adapt_simulate_embed (CCR.codec k) (CCR.keyOnlyEmbed _ _) (labelOfWord k)
        (fun _ => labelOfWord_labelBits),
      ProbOracleComp.run_simulate, ProbOracleComp.run_query]
  · simp only [OracleCodec.adapt_sample, ProbOracleComp.run_sample]

end Run

/-! ### The exact equality -/

section Exact

variable (hash : List Bool → List Bool → List Bool)

/-- **The real view is the typed real view.** For a query `(f, x)` with `x` of `f.n` bits, the
real view at parameter `k` is the words of the typed view, on `x`, of the typed garbling of
`toCircuit f`. -/
private theorem eval_prvView (k : ℕ) (query : Query ValidCircuit)
    (hx : query.input.length = query.fn.val.n) :
    ProbComp.eval ((scheme hash).prvView k query) =
      (ProbComp.eval (FreeXOR.garble (toCircuit query.fn) fullInterpretation
        (fun key t => CCR.atLevel hash k (key, false) t)
        (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k))).map
        fun G => viewWord k _ (freeCircuit query.fn)
          (G.view (BitString.ofList query.fn.val.n query.input)) := by
  have hcoins : (scheme hash).coins k query.fn =
      (k + 1) + (query.fn.val.n + query.fn.val.q) * (k + 2) := rfl
  simp only [Scheme.prvView, garble, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_bind,
    Scheme.eval_garble, ProbComp.eval_uniform, hcoins, PMF.map_comp, Function.comp_def,
    PMF.uniformOfFintype_bind_map, ← uniformList_map_offsetKey_labels (wireEquiv query.fn) k]
  refine congrArg _ (funext fun coins => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  rw [gb_eq_encodeGarbled]
  simp only [viewWord, encodeGarbled, Garbled.view, PrvView.mk.injEq]
  exact ⟨rfl, PointPermute.projectiveEncode_labelBits (n := query.fn.val.n) _ hx, rfl⟩

/-- Library infrastructure (no cited result): **The `prv.sim` advantage against the simulator
is the reduction's CCR advantage.** At parameter `k`, if every valid query that `B k` can choose
has `8 q ≤ 2 ^ k`, the `prv.sim` advantage of `B k` against `simWord hash k`, with side information
`phiXor`, equals the finite CCR advantage `CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset`
of `prvSimReduction hash B` at level `k`, read through `CCR.codec k`. -/
theorem prvSimAdvantage_simWord_eq {σ : Type} (B : ℕ → PrvSimAdversary ValidCircuit σ) (k : ℕ)
    (hq : ∀ query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      query.input.length = query.fn.val.n → 8 * query.fn.val.q ≤ 2 ^ k) :
    Experiment.advantage
        (prvSimExperiment (scheme hash) phiXor k (simWord hash k) (B k) false)
        (prvSimExperiment (scheme hash) phiXor k (simWord hash k) (B k) true) =
      CCR.advantage (CCR.atLevel hash k) CCR.offset CCR.offset
        ((CCR.codec k).adapt (prvSimReduction hash B k [])) := by
  exact (redGadget hash).prvSimAdvantage_eq_ccr_of_prog hash Subtype.val phiXor (simWord hash k) B k
    (prvSimReduction hash B k [])
    (CCR.keyOnlyEmbed (BitString (k + 1)) (BitString k))
    (CCR.keyed (fun key t => CCR.atLevel hash k (key, false) t) id (·, true))
    (fun R q => by
      change CCR.atLevel hash k (q.label + R, true + true) q.tweak + bitOffset (R, true) q.bit = _
      rw [show (true + true : Bool) = false by decide]
      rfl)
    (fun query state => FreeXOR.reduction (toCircuit query.fn) fullInterpretation
      (fun key t => CCR.atLevel hash k (key, false) t)
      (slotTweak (toCircuit query.fn).topology (freeCircuit query.fn) k)
      (BitString.ofList query.fn.val.n query.input)
      (fun V => (B k).guess state (some (viewWord k _ (freeCircuit query.fn) V))))
    (eval_run_prvSimReduction hash B k)
    (fun query state hx _ => by
      rw [FreeXOR.realGame_reduction _ _ _ _ _ _ (hfree_toCircuit query.fn) BitString.add_self,
        show (gadget hash).scheme Subtype.val = scheme hash from rfl,
        eval_prvView hash k query hx, PMF.bind_map]
      simp [FreeXOR.realGame, ProbComp.eval_bind, Function.comp_def])
    (fun query state hx hcap => by
      have hy : BitString.ofList query.fn.val.m (query.fn.val.evalCirc query.input) =
          (toCircuit query.fn).eval fullInterpretation
            (BitString.ofList query.fn.val.n query.input) := by
        have h := eval_toCircuit query.fn (BitString.ofList query.fn.val.n query.input)
        rw [BitString.ofFn_ofList hx] at h
        rw [← h, BitString.ofList_ofFn]
      rw [FreeXOR.idealGame_reduction _ _ _ _ _ _ (slotTweak_injective k query.fn hcap),
        eval_simWord, hy, PMF.bind_map]
      simp [FreeXOR.simGame, ProbComp.eval_bind, Function.comp_def])
    hq

end Exact

/-! ### Efficiency -/

section Efficiency

open Turing.MultiTapeTM

attribute [local fun_prop] PointPermute.tweak_polyTime keyHashWord_polyTime

variable {hash : List Bool → List Bool → List Bool}
  (hf : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
    (encProd encBits encBits) encBits)

include hf in
private theorem redRow_polyTime :
    ComputableInPolyTime (fun p : (RedGateIn × List (List Bool)) × ℕ =>
        redRow hash p.1.1 p.1.2 p.2)
      (encProd (encProd encRedGateIn (encList encBits)) encUnary) encBits := by
  realize_ppt [redRow, colourWord, padLabel]

include hf in
private theorem redGadget_isPolyTime : (redGadget hash).IsPolyTime where
  isFreeTable := isXorTable_polyTime
  queryLabel := by realize_ppt [redGadget]
  queryBit := by realize_ppt [redGadget, colourWord]
  outLabel := by realize_ppt [redGadget]
  outBlock := by
    have _ := redRow_polyTime hf
    realize_ppt [redGadget]

variable {σ : Type} {encσ : σ ↪ List Bool} {B : ℕ → PrvSimAdversary ValidCircuit σ}
  (hB : TwoStage.IsPPT encUnit (encQuery ValidCircuit encValidCircuit) (encSilentOption encPrvView)
    encBool encσ B)

include hf hB in
/-- **Efficiency of the reduction.** For every hash family computed in polynomial time and every
uniform strict PPT `prv.sim` adversary `B`, `prvSimReduction hash B` is uniform strict oracle
PPT. -/
theorem isOraclePPT_prvSimReduction : IsOraclePPT encBool (prvSimReduction hash B) :=
  ((redGadget_isPolyTime hf).isOraclePPT_prvSimReduction .id' hB).congr
    fun k aux _ oracle s => runWith_prvSimReductionWord_eq hash B k aux oracle s

end Efficiency

end FreeXOR

end Cslib.Crypto.Garbling
