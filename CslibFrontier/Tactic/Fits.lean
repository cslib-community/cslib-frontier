/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Tactic.WramOmega.Init
public meta import CslibFrontier.Tactic.WramOmega.Prove

/-!
# Closing word-size bounds

`Cslib.WordRAM.Fits w v` states `v < 2 ^ w`, and word-RAM proofs need many such side conditions,
one per value an instruction writes. `fits` proves them by linear arithmetic: it unfolds `Fits` in
the goal and in every hypothesis that mentions it, then runs `omega`. The hypotheses are found by
their statements, not by their names, so a bound follows from whichever word-size facts are in
context, without first choosing the fact to weaken with `Fits.of_le`. `Cslib.GenericRAM.Signed.Fits`
is unfolded in the same way when in scope.

Only hypotheses whose statements contain `Fits` are unfolded: they are added to the context in
unfolded form, and the others are left to `omega` as they are. Each power of two `2 ^ e` among
them is added as positive, which `omega` does not know by itself. `fits [h₁, h₂]` also adds the
statements of the given terms, such as a product bound that `omega` cannot derive.

When the direct linear attempt cannot close the bound, `fits` injects bounded dominance facts for
subexpressions actually appearing in the goal and arithmetic context, then runs `omega` again:

* `a / b ≤ a` (`Nat.div_le_self`), `a % b ≤ a` (`Nat.mod_le`), `a % b < b` (`Nat.mod_lt`) when
  `0 < b` is established or `b = 2 ^ k`;
* `a &&& b ≤ a` and `a &&& b ≤ b` (`Nat.and_le_left` / `Nat.and_le_right`);
* `a >>> k ≤ a` (`Nat.shiftRight_le`), and `1 <<< k = 2 ^ k` (`Nat.one_shiftLeft`) for target
  shifts;
* bottom-up post-order closure over target `^^^`, `|||`, `<<<`, and `*` subterms:
  `a ^^^ b < 2 ^ k` / `a ||| b < 2 ^ k` (`Nat.xor_lt_two_pow` / `Nat.or_lt_two_pow`, preferring
  narrower exponents before the target width), `a <<< s + 2 ^ s ≤ 2 ^ w` and `a <<< s < 2 ^ w`
  from `a < 2 ^ i` with `i + s ≤ w`, and `a * b < 2 ^ w` from `a < 2 ^ i`, `b < 2 ^ j` with
  `i + j ≤ w`;
* `k < 2 ^ k` (`Nat.lt_two_pow_self`);
* power-of-two monotonicity `(2 ^ d) * 2 ^ i ≤ 2 ^ j` when `d + i ≤ j` (`d ∈ {0, 1, 2, 3}`),
  bridging `(2 : ℤ) ^ k` to `((2 ^ k : ℕ) : ℤ)` via `Int.natCast_pow`;
* `i.val < n` (`Fin.isLt`) for `Fin.val` reads, and `b.toNat ≤ 1` (`Bool.toNat_le`);
* `x.regs i < 2 ^ w` and `x.mem a < 2 ^ w` for concrete reads of data with `Data.Bounded w x`,
  and `s.frontier < 2 ^ w` / `s.mem a < 2 ^ w` for `Memory.WellFormed w s` hypotheses in context.

When multiplication or small powers (`^ 2`..`^ 4`) appear and Stage 2 still cannot close the bound,
a third stage injects `ℕ` product-monotonicity facts (`Nat.le_mul_self`, positive-factor projections
`a ≤ a * b` / `2 * a ≤ c * a`, and pairwise factor-list bounds `∏ fᵢ ≤ ∏ gⱼ` with strict-stride
tightening `(fᵢ + 1) * … ≤ ∏ gⱼ` via `Nat.mul_le_mul`), retries `omega`, and finally tries a
heartbeat-bounded `grind only` on the cleaned arithmetic context for commutative-semiring
associativity, distributivity, and power expansion.

The fast linear path runs first, so simple linear word-size bounds incur no extra preprocessing.

The tactic fails on a goal that is not a word-size bound, naming the plain `omega` that is then the
right call, and when `omega` cannot close the unfolded goal, showing that goal and saying whether
any hypothesis `Fits w v` was found.

`fits` unfolds `Fits` and nothing else. A word-size bound that follows only once definitions of
addresses and sizes are unfolded, such as `Fits w (keysBase base n + i)` from
`Fits w (base + space n)`, is for `wram_omega` of `CslibFrontier.Tactic.WramOmega`, which unfolds
the definitions tagged `@[wram_arith]`, `Fits` among them; so is a goal of another shape that
follows from hypotheses `Fits w v`.

The simplification procedure `Cslib.WordRAM.reduceFits` rewrites `Fits w v` to `True` when `omega`
proves it from the hypotheses that mention `Fits` and target-only dominance facts (`div`, `mod`,
`and`, `shiftRight`, `Bool.toNat`), so that `ram_eval` and `ram_exact_eval` decide whether written
values fit a word without named `Fits` lemmas while keeping cost independent of context length.

## Main definitions

* `fits`: prove `Fits w v`, `v < 2 ^ w`, or `GenericRAM.Signed.Fits w z`, by `omega` with
  bounded dominance preprocessing.
* `Cslib.WordRAM.reduceFits`: target-local `Fits` simplification procedure for `ram_eval`.
-/

public meta section

namespace Cslib.Tactic.Fits

open Lean Meta Elab Tactic
open Cslib.Tactic.WramOmega (isPowerOfTwo proveOmega?)

/-- Name of `Cslib.GenericRAM.Signed.Fits`, checked without importing `GenericRAM.Signed`. -/
private def signedFitsName : Name := `Cslib.GenericRAM.Signed.Fits

/-- Names for `Memory.WellFormed` and `Memory.State.mem` (field `0` of `Memory.State`),
checked without importing `DataStructure.Memory`. -/
private def wellFormedName : Name := `Cslib.DataStructure.Memory.WellFormed
private def wellFormedFrontierFitsName : Name :=
  `Cslib.DataStructure.Memory.WellFormed.frontier_fits
private def wellFormedMemFitsName : Name := `Cslib.DataStructure.Memory.WellFormed.mem_fits
private def memStateName : Name := `Cslib.DataStructure.Memory.State
private def memStateMemName : Name := `Cslib.DataStructure.Memory.State.mem

/-- Whether `e` is a power of two `(2 : ℤ) ^ k` on integers. -/
private def isIntPowerOfTwo (e : Expr) : Bool :=
  match_expr e with
  | HPow.hPow α β _ _ b _ =>
    α.isConstOf ``Int && β.isConstOf ``Nat &&
      match_expr b with
      | OfNat.ofNat _ n _ => n.rawNatLit? == some 2 || n.nat? == some 2
      | Int.ofNat n => n.rawNatLit? == some 2 || n.nat? == some 2
      | _ => false
  | _ => false

/-- Exponent `k` of `(2 : ℤ) ^ k`, if `e` is one. -/
private def intPowerExp? (e : Expr) : Option Expr :=
  if isIntPowerOfTwo e then
    let_expr HPow.hPow _ _ _ _ _ k := e | none
    some k
  else none

/-- Unfold `Cslib.WordRAM.Fits` (and `Cslib.GenericRAM.Signed.Fits` when visible) everywhere in
`e`. -/
private def unfoldFits (e : Expr) : CoreM Expr := do
  let env ← getEnv
  let hasSigned := match env.find? signedFitsName with
    | some info => info.hasValue
    | none => false
  deltaExpand e fun n => n == ``Cslib.WordRAM.Fits || (hasSigned && n == signedFitsName)

/-- Whether `e` mentions `Cslib.WordRAM.Fits`. -/
private def mentionsWordFits (e : Expr) : Bool :=
  (e.find? (·.isConstOf ``Cslib.WordRAM.Fits)).isSome

/-- Whether `e` mentions `Cslib.WordRAM.Fits` or `Cslib.GenericRAM.Signed.Fits`. -/
private def mentionsFits (e : Expr) : Bool :=
  (e.find? fun t => t.isConstOf ``Cslib.WordRAM.Fits || t.isConstOf signedFitsName).isSome

/-- Whether `e` is a word-size bound: it mentions `Fits`, or is `v < 2 ^ k` (on `ℕ` or `ℤ`), or
`-(2 ^ k : ℤ) ≤ v`. -/
private def isWordBound (e : Expr) : Bool :=
  mentionsFits e || match_expr e with
    | LT.lt _ _ _ b => isPowerOfTwo b || isIntPowerOfTwo b
    | LE.le _ _ a _ =>
      match_expr a with
      | Neg.neg _ _ p => isIntPowerOfTwo p
      | _ => false
    | _ => false

/-- The hypotheses whose statements mention `Fits`, with `Fits` unfolded in their statements. -/
private def fitsHypotheses (includeSigned : Bool := true) : MetaM (Array Hypothesis) := do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let type ← instantiateMVars d.type
    let ok := if includeSigned then mentionsFits type else mentionsWordFits type
    unless ok do return acc
    unless ← isProp type do return acc
    return acc.push { userName := d.userName, type := ← unfoldFits type, value := d.toExpr }

/-- Extract a natural-number binary application matching either an `H*` form or `Nat.*`. -/
@[noinline]
private def natBinArgs? (hName natName : Name) (t : Expr) : Option (Expr × Expr) :=
  if t.isAppOfArity hName 6 then
    if (t.getArg! 0).isConstOf ``Nat && (t.getArg! 1).isConstOf ``Nat then
      some (t.getArg! 4, t.getArg! 5)
    else none
  else if t.isAppOfArity natName 2 then
    some (t.getArg! 0, t.getArg! 1)
  else none

private def natDivArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HDiv.hDiv ``Nat.div t

private def natModArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HMod.hMod ``Nat.mod t

private def natAndArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HAnd.hAnd ``Nat.land t

private def natOrArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HOr.hOr ``Nat.lor t

private def natXorArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HXor.hXor ``Nat.xor t

private def natShiftRightArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HShiftRight.hShiftRight ``Nat.shiftRight t

private def natShiftLeftArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HShiftLeft.hShiftLeft ``Nat.shiftLeft t

private def natMulArgs? (t : Expr) : Option (Expr × Expr) :=
  natBinArgs? ``HMul.hMul ``Nat.mul t

/-- Extract the closed `Nat` literal of `e` (`NatLit` or `OfNat.ofNat Nat n _`). -/
@[noinline]
private def natLit? (e : Expr) : Option ℕ :=
  match e.nat? with
  | some n => some n
  | none =>
    match e.rawNatLit? with
    | some n => some n
    | none =>
      match_expr e with
      | OfNat.ofNat α n _ => if α.isConstOf ``Nat then n.rawNatLit? else none
      | _ => none

@[noinline] private def natAdd2 (a b : Expr) : MetaM Expr := mkAppM ``HAdd.hAdd #[a, b]
@[noinline] private def natPow2 (k : Expr) : MetaM Expr := mkAppM ``HPow.hPow #[mkNatLit 2, k]
@[noinline] private def natLt (a b : Expr) : MetaM Expr := mkAppM ``LT.lt #[a, b]

/-- Bridge `((2 ^ k : ℕ) : ℤ) = t` for an integer power-of-two term `t = (2 : ℤ) ^ k`. -/
@[noinline]
private def mkIntPowBridge? (t k : Expr) : MetaM (Option Hypothesis) := do
  try
    let natPow ← natPow2 k
    let lhs ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some natPow]
    let type ← mkAppM ``Eq #[lhs, t]
    let raw := mkApp2 (mkConst ``Int.natCast_pow) (mkNatLit 2) k
    unless ← isDefEq type (← inferType raw) do return none
    let value ← mkExpectedTypeHint raw type
    return some { userName := `this, type, value }
  catch _ => return none

/-- Build a proof of `(2 ^ d) * 2 ^ k₁ ≤ 2 ^ k₂` (or `2 ^ k₁ ≤ 2 ^ k₂` when `d = 0`) from
`hle : d + k₁ ≤ k₂` (respectively `k₁ ≤ k₂`). -/
@[noinline]
private def mkTwoPowGapLe (d : ℕ) (k₁ k₂ hle : Expr) : MetaM Expr := do
  if d == 0 then
    mkAppOptM ``Nat.pow_le_pow_right
      #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some k₁, some k₂, some hle]
  else
    let dk₁ ← natAdd2 (mkNatLit d) k₁
    let hpow ← mkAppOptM ``Nat.pow_le_pow_right
      #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some dk₁, some k₂, some hle]
    let heq ← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) (mkNatLit d) k₁]
    let lhs ← mkAppM ``HMul.hMul #[mkNatLit (Nat.pow 2 d), ← natPow2 k₁]
    let ty ← mkAppM ``LE.le #[lhs, ← natPow2 k₂]
    let prf ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_of_eq #[heq], hpow]
    mkExpectedTypeHint prf ty

/-- Build a proof of `a <<< s + 2 ^ s ≤ 2 ^ w` from `ha : a < 2 ^ i` and `hle : i + s ≤ w`. -/
@[noinline]
private def mkShiftLeftAddTwoPowLe (a s i w ha hle : Expr) : MetaM Expr := do
  let powS ← natPow2 s
  let h1 ← mkAppM ``Nat.add_le_add_right
    #[← mkAppM ``Nat.le_of_eq #[mkApp2 (mkConst ``Nat.shiftLeft_eq) a s], powS]
  let h2 ← mkAppM ``Nat.le_of_eq #[← mkAppM ``Eq.symm #[mkApp2 (mkConst ``Nat.add_one_mul) a powS]]
  let h3 ← mkAppM ``Nat.mul_le_mul_right #[powS, ha]
  let h4 ← mkAppM ``Nat.le_of_eq
    #[← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) i s]]
  let isSum ← natAdd2 i s
  let h5 ← mkAppOptM ``Nat.pow_le_pow_right
    #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some isSum, some w, some hle]
  let h12 ← mkAppM ``Nat.le_trans #[h1, h2]
  let h13 ← mkAppM ``Nat.le_trans #[h12, h3]
  let h14 ← mkAppM ``Nat.le_trans #[h13, h4]
  mkAppM ``Nat.le_trans #[h14, h5]

/-- Build a proof of `a * b < 2 ^ w` from `ha : a < 2 ^ i`, `hb : b < 2 ^ j`, `hle : i + j ≤ w`. -/
@[noinline]
private def mkMulLtTwoPow (i j w ha hb hle : Expr) : MetaM Expr := do
  let h1 ← mkAppM ``Nat.mul_lt_mul_of_lt_of_lt #[ha, hb]
  let h2 ← mkAppM ``Eq.symm #[mkApp3 (mkConst ``Nat.pow_add) (mkNatLit 2) i j]
  let h3 ← mkAppM ``Nat.lt_of_lt_of_le #[h1, ← mkAppM ``Nat.le_of_eq #[h2]]
  let ijSum ← natAdd2 i j
  let h4 ← mkAppOptM ``Nat.pow_le_pow_right
    #[some (mkNatLit 2), some (mkConst ``Nat.two_pos), some ijSum, some w, some hle]
  mkAppM ``Nat.lt_of_lt_of_le #[h3, h4]

/-- The facts `0 < 2 ^ e` for the powers of two in `es`, plus `((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k`
bridges for integer powers of two. `omega` reads `2 ^ e` as an atom without knowing that it is
positive, which a bound such as `Fits w (2 ^ e - 1)` needs. -/
private def powerFacts (es : Array Expr) : MetaM (Array Hypothesis) := do
  let powers ← IO.mkRef (#[] : Array Expr)
  let intPowers ← IO.mkRef (#[] : Array (Expr × Expr))
  for e in es do
    forEachExpr e fun t => do
      if t.hasLooseBVars then return
      if isPowerOfTwo t && !(← powers.get).contains t then powers.modify (·.push t)
      if let some k := intPowerExp? t then
        if !(← intPowers.get).any (·.1 == t) then intPowers.modify (·.push (t, k))
  let mut facts : Array Hypothesis := #[]
  for (t, k) in ← intPowers.get do
    let np ← natPow2 k
    if !(← powers.get).contains np then powers.modify (·.push np)
    if let some h ← mkIntPowBridge? t k then facts := facts.push h
  for t in ← powers.get do
    let_expr HPow.hPow _ _ _ _ _ k := t | continue
    let type ← mkAppM ``LT.lt #[mkNatLit 0, t]
    let value := mkApp (mkConst ``Nat.two_pow_pos) k
    if ← isDefEq type (← inferType value) then
      facts := facts.push { userName := `this, type, value }
  return facts

/-- Collector state for Stage 2 dominance facts, avoiding duplicate assertions. -/
private structure FactPool where
  facts : Array Hypothesis := #[]
  seen : Std.HashSet Expr := {}

@[noinline]
private def pushFact (pool : IO.Ref FactPool) (value : Expr) (type? : Option Expr := none) :
    MetaM Unit := do
  let type ← match type? with
    | some ty => pure ty
    | none => inferType value
  if type.hasLooseBVars || type.hasExprMVar then return
  if (← pool.get).seen.contains type then return
  pool.modify fun s =>
    { facts := s.facts.push { userName := `this, type, value }, seen := s.seen.insert type }

@[noinline]
private def tryPush (pool : IO.Ref FactPool) (act : MetaM Expr) : MetaM Unit := do
  try pushFact pool (← act) catch _ => pure ()

@[noinline]
private def tryRun (act : MetaM Unit) : MetaM Unit := do
  try act catch _ => pure ()

@[noinline]
private def tryRunOk (act : MetaM Unit) : MetaM Bool := do
  try act; return true catch _ => return false

/-- Node count bounded by `limit` to skip huge algebraic equalities in side-queries. -/
private def exprSmall (e : Expr) (limit : ℕ := 96) : Bool :=
  go e limit |>.isSome
where
  go : Expr → ℕ → Option ℕ
  | _, 0 => none
  | .app f a, n + 1 => match go f n with | some r => go a r | none => none
  | .lam _ _ b _, n + 1 => go b n
  | .forallE _ t b _, n + 1 => match go t n with | some r => go b r | none => none
  | .letE _ _ v b _, n + 1 => match go v n with | some r => go b r | none => none
  | .mdata _ b, n + 1 => go b n
  | .proj _ _ s, n + 1 => go s n
  | _, n + 1 => some n

/-- Whether `type` is an arithmetic proposition worth scanning for subexpressions. -/
private partial def isSimpleArithProp (type : Expr) : Bool :=
  match_expr type with
  | Eq α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | Ne α _ _ => α.isConstOf ``Nat || α.isConstOf ``Int || α.isAppOfArity ``Fin 1
  | LE.le α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | LT.lt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | GE.ge α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | GT.gt α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | Dvd.dvd α _ _ _ => α.isConstOf ``Nat || α.isConstOf ``Int
  | Not p => isSimpleArithProp p
  | And p q => isSimpleArithProp p || isSimpleArithProp q
  | Or p q => isSimpleArithProp p || isSimpleArithProp q
  | _ => mentionsFits type

/-- Whether `e` contains a `2 ^ _` term (used to keep exponent-only queries separate from word-size
hypotheses when proving `k₁ ≤ k₂`). -/
private def hasPowTwo (e : Expr) : Bool :=
  (e.find? fun t => isPowerOfTwo t || isIntPowerOfTwo t).isSome

/-- Per-query heartbeat budget (in thousands) for internal side-queries to `Omega.omega`. -/
private def microMaxHeartbeats : ℕ := 2000

/-- Total heartbeat budget (in thousands) that Stage 2 side-queries may spend on one `fits` call. -/
private def stage2QueryBudget : ℕ := 30000

private def underBudget (startHb : ℕ) : CoreM Bool := do
  return (← IO.getNumHeartbeats) - startHb ≤ stage2QueryBudget * 1000

/-- Try to prove `prop` using `Omega.omega` with a tiny heartbeat budget over `proofs`. -/
@[noinline]
private def tryOmegaQuick (startHb : ℕ) (proofs : List Expr) (prop : Expr) :
    MetaM (Option Expr) := do
  if prop.hasLooseBVars || prop.hasExprMVar then return none
  unless ← underBudget startHb do return none
  proveOmega? microMaxHeartbeats proofs prop

/-- Fast syntactic lookup in context or `extra` for a proof whose type is `prop`. -/
@[noinline]
private def findExactProof? (extra : Array Hypothesis) (prop : Expr) : MetaM (Option Expr) := do
  let p := prop.cleanupAnnotations
  for h in extra do
    if h.type.cleanupAnnotations == p then
      return some (← mkExpectedTypeHint h.value h.type)
  (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    let eq := (← instantiateMVars d.type).cleanupAnnotations == p
    return if eq then some d.toExpr else none

/-- Prove a `Nat` order relation `a ≤ b` by literal `decide` if closed, else `tryOmegaQuick`. -/
@[noinline]
private def proveNatLe? (startHb : ℕ) (proofs : List Expr) (a b : Expr) :
    MetaM (Option Expr) := do
  if a == b then
    return some (mkApp (mkConst ``Nat.le_refl) a)
  if let (some na, some nb) := (natLit? a, natLit? b) then
    if na ≤ nb then
      return some (← mkDecideProof (← mkAppM ``LE.le #[a, b]))
    else
      return none
  tryOmegaQuick startHb proofs (← mkAppM ``LE.le #[a, b])

private def maxPowExps : ℕ := 10
private def maxDominanceFacts : ℕ := 96

/-- Extract the target's outer `2 ^ w` exponent, if the goal has the form `v < 2 ^ w` or
`-(2 ^ w : ℤ) ≤ v` / `v < (2 : ℤ) ^ w`. -/
private partial def targetPowExp? (target : Expr) : Option (Bool × Expr) :=
  match_expr target with
  | LT.lt _ _ _ rhs =>
    if isPowerOfTwo rhs then
      let_expr HPow.hPow _ _ _ _ _ w := rhs | none
      some (false, w)
    else if let some w := intPowerExp? rhs then
      some (true, w)
    else none
  | And p _ => targetPowExp? p
  | _ => none

/-- Simple local `Data.Bounded w' x` hypotheses as `(proof, width, dataExpr)`. -/
@[noinline]
private def collectBoundedHyps : MetaM (Array (Expr × Expr × Expr)) := do
  (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let ty := (← instantiateMVars d.type).cleanupAnnotations
    let_expr Cslib.WordRAM.Data.Bounded _ w x := ty | return acc
    return acc.push (d.toExpr, w, x)

/-- Post-order composite operation tag for Stage 2 target closure. -/
private inductive TargetOp
  | xor | or | shl | mul

/-- Unfold `Fits` on a derived bound proof and record its width exponent. -/
@[noinline]
private def pushFitsFact (pool : IO.Ref FactPool) (natExps : IO.Ref (Array Expr))
    (prf w : Expr) : MetaM Unit := do
  tryRun do
    let ty ← unfoldFits (← inferType prf)
    pushFact pool (← mkExpectedTypeHint prf ty) (some ty)
    if !w.hasLooseBVars && !w.hasExprMVar then
      let cur ← natExps.get
      if cur.size < maxPowExps && !cur.contains w then
        natExps.modify (·.push w)

/-- Record a power-of-two exponent `k` up to `maxPowExps`. -/
@[noinline]
private def recordExp (natExps : IO.Ref (Array Expr)) (k : Expr) : MetaM Unit := do
  if k.hasLooseBVars || k.hasExprMVar then return
  let cur ← natExps.get
  if cur.size < maxPowExps && !cur.contains k then
    natExps.modify (·.push k)

/-- Extract local dominance facts from a single visited expression `t`. -/
@[noinline]
private def visitDominanceNode (pool : IO.Ref FactPool) (natExps : IO.Ref (Array Expr))
    (modDivisors : IO.Ref (Array (Expr × Expr))) (bounded wellFormed : Array (Expr × Expr × Expr))
    (hasWfMem : Bool) (inTarget : Bool) (t : Expr) : MetaM Unit := do
  if (← pool.get).facts.size ≥ maxDominanceFacts then return
  if isPowerOfTwo t then
    let_expr HPow.hPow _ _ _ _ _ k := t | pure ()
    recordExp natExps k
  if let some k := intPowerExp? t then
    recordExp natExps k
    if let some h ← mkIntPowBridge? t k then
      pushFact pool h.value (some h.type)
  if let some (a, b) := natDivArgs? t then
    tryPush pool (mkAppM ``Nat.div_le_self #[a, b])
  if let some (a, b) := natModArgs? t then
    tryPush pool (mkAppM ``Nat.mod_le #[a, b])
    if isPowerOfTwo b then
      let_expr HPow.hPow _ _ _ _ _ k := b | pure ()
      tryPush pool (mkAppM ``Nat.mod_lt #[a, mkApp (mkConst ``Nat.two_pow_pos) k])
    else
      modDivisors.modify (·.push (a, b))
  if let some (a, b) := natAndArgs? t then
    tryPush pool (mkAppOptM ``Nat.and_le_left #[some a, some b])
    tryPush pool (mkAppOptM ``Nat.and_le_right #[some a, some b])
  if let some (a, k) := natShiftRightArgs? t then
    tryPush pool (mkAppM ``Nat.shiftRight_le #[a, k])
  if inTarget then
    if let some (a, k) := natShiftLeftArgs? t then
      if natLit? a == some 1 then
        tryRun do
          pushFact pool (mkApp (mkConst ``Nat.one_shiftLeft) k)
          recordExp natExps k
  if t.isAppOfArity ``Bool.toNat 1 then
    tryRun do
      pushFact pool (mkApp (mkConst ``Bool.toNat_le) (t.getArg! 0))
      if inTarget then recordExp natExps (mkNatLit 1)
  if t.isAppOfArity ``Fin.val 2 then
    let n := t.getArg! 0
    let i := t.getArg! 1
    tryRun do
      pushFact pool (mkApp2 (mkConst ``Fin.isLt) n i)
      if isPowerOfTwo n then
        let_expr HPow.hPow _ _ _ _ _ k := n | pure ()
        recordExp natExps k
  else if let .proj ``Fin 0 i := t then
    tryRun do
      let ity ← whnfR (← inferType i)
      match_expr ity with
      | Fin n =>
        pushFact pool (mkApp2 (mkConst ``Fin.isLt) n i)
        if isPowerOfTwo n then
          let_expr HPow.hPow _ _ _ _ _ k := n | pure ()
          recordExp natExps k
      | _ => pure ()
  unless bounded.isEmpty do
    match_expr t with
    | Cslib.WordRAM.Data.regs _ x i =>
      for (hb, w, xb) in bounded do
        if x == xb then
          tryRun do pushFitsFact pool natExps (mkApp (← mkAppM ``And.left #[hb]) i) w
    | Cslib.WordRAM.Data.mem _ x a =>
      for (hb, w, xb) in bounded do
        if x == xb then
          tryRun do pushFitsFact pool natExps (mkApp (← mkAppM ``And.right #[hb]) a) w
    | _ => pure ()
  if hasWfMem && !wellFormed.isEmpty then
    let memRead? :=
      if t.isAppOfArity memStateMemName 2 then some (t.getArg! 0, t.getArg! 1)
      else match t with
        | .app (.proj n 0 s) a => if n == memStateName then some (s, a) else none
        | _ => none
    if let some (s, a) := memRead? then
      for (hb, w, sb) in wellFormed do
        if s == sb then
          pushFitsFact pool natExps (mkApp4 (mkConst wellFormedMemFitsName) w s hb a) w

/-- Collect Stage 2 local-context roots, linear/exponent proofs, and `Memory.WellFormed` hyps. -/
@[noinline]
private def scanDominanceLCtx (target : Expr) :
    MetaM (Array Expr × Array Expr × Array Expr × Array (Expr × Expr × Expr)) := do
  (← getLCtx).foldlM (init := (#[], #[], #[], #[])) fun (roots, lin, exp, wf) d => do
    if d.isImplementationDetail then return (roots, lin, exp, wf)
    let ty ← instantiateMVars d.type
    let tyClean := ty.cleanupAnnotations
    let wf := if tyClean.isAppOfArity wellFormedName 2 then
        wf.push (d.toExpr, tyClean.getArg! 0, tyClean.getArg! 1)
      else wf
    let mut roots := roots
    if let some v := d.value? then
      let v ← instantiateMVars v
      if (target.find? (· == d.toExpr)).isSome && exprSmall v 128 then
        roots := roots.push v
    let mut lin := lin
    let mut exp := exp
    if ← isProp ty then
      if isSimpleArithProp ty && exprSmall ty 160 then
        roots := roots.push ty
        lin := lin.push d.toExpr
        if !hasPowTwo ty then exp := exp.push d.toExpr
    return (roots, lin, exp, wf)

/-- Stage 2 sub-pass: add `2 ^ d * 2 ^ k₁ ≤ 2 ^ k₂` monotonicity facts across exponent pairs. -/
@[noinline]
private def addPowMonoFacts (startHb : ℕ) (pool : IO.Ref FactPool) (exps : Array Expr)
    (expList : List Expr) : MetaM Unit := do
  let n := exps.size
  for i in [:n] do
    for j in [:n] do
      if i == j then continue
      if (← pool.get).facts.size ≥ maxDominanceFacts then return
      unless ← underBudget startHb do return
      let k₁ := exps[i]!
      let k₂ := exps[j]!
      if let some hle0 ← proveNatLe? startHb expList k₁ k₂ then
        let (d, hle) ← do
          if let some hle2 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 2) k₁) k₂ then
            if let some hle3 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 3) k₁) k₂ then
              pure (3, hle3)
            else pure (2, hle2)
          else if let some hle1 ← proveNatLe? startHb expList (← natAdd2 (mkNatLit 1) k₁) k₂ then
            pure (1, hle1)
          else pure (0, hle0)
        tryPush pool (mkTwoPowGapLe d k₁ k₂ hle)

/-- Stage 2 sub-pass: process one post-order target composite op (`^^^`, `|||`, `<<<`, `*`). -/
@[noinline]
private def processTargetOp (startHb : ℕ) (pool : IO.Ref FactPool) (expList : List Expr)
    (targetWs orderedExps : Array Expr) (curFacts : Array Hypothesis) (curProofs : List Expr)
    (op : TargetOp) (t a b : Expr) : MetaM Unit := do
  let proveLtPow (x k : Expr) : MetaM (Option Expr) := do
    let p ← natLt x (← natPow2 k)
    match ← findExactProof? curFacts p with
    | some h => pure (some h)
    | none => tryOmegaQuick startHb curProofs p
  match op with
  | .shl =>
    for w in targetWs do
      let mut found := false
      for i in orderedExps do
        if found then break
        let some hle ← proveNatLe? startHb expList (← natAdd2 i b) w | continue
        let some ha ← proveLtPow a i | continue
        if ← tryRunOk do
          let hsum ← mkShiftLeftAddTwoPowLe a b i w ha hle
          let hpos := mkApp (mkConst ``Nat.two_pow_pos) b
          pushFact pool hpos
          pushFact pool hsum
          pushFact pool (← mkAppM ``Nat.lt_of_lt_of_le
            #[← mkAppOptM ``Nat.lt_add_of_pos_right #[some t, none, some hpos], hsum])
        then found := true
  | .mul =>
    let mut goodA : Array (Expr × Expr) := #[]
    let mut goodB : Array (Expr × Expr) := #[]
    for i in orderedExps do
      if let some ha ← proveLtPow a i then goodA := goodA.push (i, ha)
      if let some hb ← proveLtPow b i then goodB := goodB.push (i, hb)
    for w in targetWs do
      let mut found := false
      for (i, ha) in goodA do
        if found then break
        for (j, hb) in goodB do
          if found then break
          let some hle ← proveNatLe? startHb expList (← natAdd2 i j) w | continue
          if ← tryRunOk do
            pushFact pool (← mkMulLtTwoPow i j w ha hb hle)
          then found := true
  | .xor | .or =>
    let lem := match op with | .xor => ``Nat.xor_lt_two_pow | _ => ``Nat.or_lt_two_pow
    let mut done := false
    for k in orderedExps do
      if done then break
      let pow ← natPow2 k
      let some ha ← findExactProof? curFacts (← natLt a pow) | continue
      let some hb ← findExactProof? curFacts (← natLt b pow) | continue
      if ← tryRunOk do
        pushFact pool (← mkAppOptM lem #[some a, some b, some k, some ha, some hb])
      then done := true
    unless done do
      for k in orderedExps do
        if done then break
        unless ← underBudget startHb do break
        let some ha ← proveLtPow a k | continue
        let some hb ← proveLtPow b k | continue
        if ← tryRunOk do
          pushFact pool (← mkAppOptM lem #[some a, some b, some k, some ha, some hb])
        then done := true

/-- Build `fits`'s Stage 2 dominance facts from `roots` (unfolded goal, unfolded `Fits` hyps, user
terms, and small local arithmetic hyps), with bottom-up `^^^`/`|||`/`<<<`/`*` closure scoped to
`target` and a strict total heartbeat budget. -/
@[noinline]
private def dominanceFacts (baseHyps : Array Hypothesis) (target : Expr) :
    MetaM (Array Hypothesis) := do
  let startHb ← IO.getNumHeartbeats
  let pool ← IO.mkRef ({} : FactPool)
  let mut roots : Array Expr := #[target]
  let mut linProofs : Array Expr := #[]
  let mut expProofs : Array Expr := #[]
  let env ← getEnv
  for h in baseHyps do
    roots := roots.push h.type
    if !h.type.isForall then
      let hprf ← mkExpectedTypeHint h.value h.type
      linProofs := linProofs.push hprf
      if !hasPowTwo h.type && exprSmall h.type 128 then
        expProofs := expProofs.push hprf
      else if h.type.isAppOfArity ``And 2 then
        let p := h.type.getArg! 0
        if !hasPowTwo p && exprSmall p 128 then
          try expProofs := expProofs.push (← mkAppM ``And.left #[hprf]) catch _ => pure ()
  let (lctxRoots, lctxLin, lctxExp, wellFormed) ← scanDominanceLCtx target
  roots := roots ++ lctxRoots
  linProofs := linProofs ++ lctxLin
  expProofs := expProofs ++ lctxExp
  let bounded ← collectBoundedHyps
  let natExps ← IO.mkRef (#[] : Array Expr)
  let modDivisors ← IO.mkRef (#[] : Array (Expr × Expr))
  if env.contains wellFormedFrontierFitsName then
    for (hb, w, sb) in wellFormed do
      pushFitsFact pool natExps (mkApp3 (mkConst wellFormedFrontierFitsName) w sb hb) w
  let hasWfMem := env.contains wellFormedMemFitsName
  let rec visit (inTarget : Bool) (t : Expr) (visited : IO.Ref (Std.HashSet Expr)) :
      MetaM Unit := do
    if t.hasLooseBVars then return
    if (← visited.get).contains t then return
    visited.modify (·.insert t)
    match t with
    | .app fn arg => visit inTarget fn visited; visit inTarget arg visited
    | .mdata _ b => visit inTarget b visited
    | .proj _ _ s => visit inTarget s visited
    | .letE _ _ v b _ => visit inTarget v visited; visit inTarget b visited
    | _ => pure ()
    visitDominanceNode pool natExps modDivisors bounded wellFormed hasWfMem inTarget t
  let visited ← IO.mkRef ({} : Std.HashSet Expr)
  visit true target visited
  for r in roots.extract 1 roots.size do
    visit false r visited
  let exps ← natExps.get
  for k in exps do
    tryRun do
      pushFact pool (mkApp (mkConst ``Nat.two_pow_pos) k)
      pushFact pool (← mkAppOptM ``Nat.lt_two_pow_self #[some k])
  let expList := expProofs.toList
  -- Check `0 < b` for non-power-of-two `a % b` terms.
  for (a, b) in ← modDivisors.get do
    if (← pool.get).facts.size ≥ maxDominanceFacts then break
    let posProp ← natLt (mkNatLit 0) b
    if let some c := natLit? b then
      if c > 0 then
        tryPush pool (mkAppM ``Nat.mod_lt #[a, ← mkDecideProof posProp])
    else
      let hpos? ← match ← findExactProof? (← pool.get).facts posProp with
        | some p => pure (some p)
        | none => tryOmegaQuick startHb expList posProp
      if let some hpos := hpos? then
        tryPush pool (mkAppM ``Nat.mod_lt #[a, hpos])
  -- Check literal lower-bound exponent for concrete `Fits w c` / `c < 2 ^ w` goals.
  match_expr target with
  | LT.lt α _ lhs rhs =>
    if α.isConstOf ``Nat && isPowerOfTwo rhs then
      let_expr HPow.hPow _ _ _ _ _ w := rhs | pure ()
      if let some c := natLit? lhs then
        if c > 0 then
          let m := c.log2 + 1
          if m ≤ 64 then
            let mExpr := mkNatLit m
            if let some hle ← proveNatLe? startHb expList mExpr w then
              tryPush pool (mkTwoPowGapLe 0 mExpr w hle)
  | _ => pure ()
  addPowMonoFacts startHb pool exps expList
  -- Collect post-order `^^^`/`|||`, `<<<`, and `*` terms inside `target` in one bottom-up pass.
  let targetOps ← IO.mkRef (#[] : Array (TargetOp × Expr × Expr × Expr))
  let bwCount ← IO.mkRef (0 : ℕ)
  let shlCount ← IO.mkRef (0 : ℕ)
  let mulCount ← IO.mkRef (0 : ℕ)
  let rec visitTarget (t : Expr) (seen : IO.Ref (Std.HashSet Expr)) : MetaM Unit := do
    if t.hasLooseBVars then return
    if (← seen.get).contains t then return
    seen.modify (·.insert t)
    match t with
    | .app fn arg => visitTarget fn seen; visitTarget arg seen
    | .mdata _ b => visitTarget b seen
    | .proj _ _ s => visitTarget s seen
    | .letE _ _ v b _ => visitTarget v seen; visitTarget b seen
    | _ => pure ()
    if let some (a, b) := natXorArgs? t then
      if (← bwCount.get) < 16 then
        bwCount.modify (· + 1)
        targetOps.modify (·.push (.xor, t, a, b))
    else if let some (a, b) := natOrArgs? t then
      if (← bwCount.get) < 16 then
        bwCount.modify (· + 1)
        targetOps.modify (·.push (.or, t, a, b))
    else if let some (a, s) := natShiftLeftArgs? t then
      if natLit? a != some 1 && (← shlCount.get) < 6 then
        shlCount.modify (· + 1)
        targetOps.modify (·.push (.shl, t, a, s))
    else if let some (a, b) := natMulArgs? t then
      if (natLit? a).isNone && (natLit? b).isNone && (← mulCount.get) < 6 then
        mulCount.modify (· + 1)
        targetOps.modify (·.push (.mul, t, a, b))
  let targetSeen ← IO.mkRef ({} : Std.HashSet Expr)
  let letVals ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if d.isImplementationDetail then return acc
    let some v := d.value? | return acc
    let v ← instantiateMVars v
    if (target.find? (· == d.toExpr)).isSome && exprSmall v 64 then return acc.push v
    return acc
  for v in letVals do
    visitTarget v targetSeen
  visitTarget target targetSeen
  let targetWs := match targetPowExp? target with
    | some (false, w) => #[w]
    | _ => exps
  let orderedExps := exps.filter (!targetWs.contains ·) ++ exps.filter (targetWs.contains ·)
  let ops ← targetOps.get
  unless ops.isEmpty || exps.isEmpty do
    for (op, t, a, b) in ops do
      if (← pool.get).facts.size ≥ maxDominanceFacts then break
      unless ← underBudget startHb do break
      let curFacts := (← pool.get).facts
      let ps ← curFacts.mapM fun h => mkExpectedTypeHint h.value h.type
      processTargetOp startHb pool expList targetWs orderedExps curFacts (linProofs ++ ps).toList
        op t a b
  return (← pool.get).facts

/-- Extract `(a, k)` from `a ^ k` on `ℕ` when `k` is a closed literal in `{2, 3, 4}` and `a` is
non-literal. -/
private def natPowLitArgs? (t : Expr) : Option (Expr × ℕ) :=
  let pair? := match_expr t with
    | HPow.hPow α β _ _ a k => if α.isConstOf ``Nat && β.isConstOf ``Nat then some (a, k) else none
    | Nat.pow a k => some (a, k)
    | _ => none
  match pair? with
  | some (a, k) =>
    if (natLit? a).isSome then none
    else match natLit? k with
      | some n => if 2 ≤ n && n ≤ 4 then some (a, n) else none
      | none => none
  | none => none

/-- Whether `e` contains a nonlinear `ℕ` product (`a * b` with two non-literal factors) or small
non-power-of-two power `a ^ k` (`2 ≤ k ≤ 4`). -/
private def hasNonlinearArith (e : Expr) : Bool :=
  (e.find? fun t =>
    if let some (a, b) := natMulArgs? t then (natLit? a).isNone && (natLit? b).isNone
    else (natPowLitArgs? t).isSome).isSome

/-- Flatten a `ℕ` product or small power into its non-literal factors (capped at 4). -/
private partial def flattenNatMul (t : Expr) : Array Expr :=
  go t #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    if acc.size ≥ 4 then acc
    else if (natLit? e).isSome then acc
    else if let some (a, b) := natMulArgs? e then go b (go a acc)
    else if let some (a, k) := natPowLitArgs? e then
      acc ++ Array.replicate (min k (4 - acc.size)) a
    else acc.push e

/-- Build a left-associated `ℕ` product expression `f₀ * f₁ * …` for a non-empty array `fs`. -/
private def mkNatProd (fs : Array Expr) : MetaM Expr :=
  fs.foldlM (start := 1) (init := fs[0]!) fun acc f => mkAppM ``HMul.hMul #[acc, f]

/-- Collect distinct non-literal factor arrays of `ℕ` products/powers occurring in `roots`.
When `includeConstMul` is true, also records `#[c, x]` for constant multiples `c * x` (`c ≥ 2`). -/
private def collectMulFactors (roots : Array Expr) (includeConstMul : Bool)
    (limit : ℕ := 16) : MetaM (Array (Array Expr)) := do
  let out ← IO.mkRef (#[] : Array (Array Expr))
  let push (fs : Array Expr) : MetaM Unit := do
    let cur ← out.get
    if cur.size < limit && !cur.contains fs then out.modify (·.push fs)
  for r in roots do
    forEachExpr r fun t => do
      if t.hasLooseBVars || (← out.get).size ≥ limit then return
      if (natMulArgs? t).isSome || (natPowLitArgs? t).isSome then
        let fs := flattenNatMul t
        if 2 ≤ fs.size then
          push fs
        else if includeConstMul then
          if let some (a, b) := natMulArgs? t then
            if (natLit? a).any (· ≥ 2) && (natLit? b).isNone then push #[a, b]
            else if (natLit? b).any (· ≥ 2) && (natLit? a).isNone then push #[b, a]
  out.get

/-- Match each factor in `fs` to a distinct factor in `gs` via `proveNatLe?`, trying exact syntactic
matches first to minimize `omega` queries. -/
private partial def matchFactors (startHb : ℕ) (linProofs : List Expr)
    (fs gs : Array Expr) : MetaM (Option (Array (Expr × Expr × Expr) × Array Expr)) :=
  go 0 (Array.replicate gs.size false) #[]
where
  go (idx : ℕ) (used : Array Bool) (acc : Array (Expr × Expr × Expr)) :
      MetaM (Option (Array (Expr × Expr × Expr) × Array Expr)) := do
    if idx ≥ fs.size then
      let mut rest : Array Expr := #[]
      for j in [:gs.size] do
        if !used[j]! then rest := rest.push gs[j]!
      return some (acc, rest)
    unless ← underBudget startHb do return none
    let f := fs[idx]!
    for j in [:gs.size] do
      if !used[j]! && f == gs[j]! then
        let h := mkApp (mkConst ``Nat.le_refl) f
        if let some r ← go (idx + 1) (used.set! j true) (acc.push (f, gs[j]!, h)) then
          return some r
    for j in [:gs.size] do
      if !used[j]! && f != gs[j]! then
        if let some h ← proveNatLe? startHb linProofs f gs[j]! then
          if let some r ← go (idx + 1) (used.set! j true) (acc.push (f, gs[j]!, h)) then
            return some r
    return none

/-- Chain `acc : lhs ≤ curRhs` with `Nat.le_mul_of_pos_right` for each `(u, hu : 1 ≤ u)`. -/
private def chainPosMul (acc curRhs : Expr) (factors : Array (Expr × Expr)) : MetaM Expr :=
  (·.1) <$> factors.foldlM (init := (acc, curRhs)) fun (prf, rhs) (u, hu) => do
    let prf' ← mkAppM ``Nat.le_trans #[prf, ← mkAppM ``Nat.le_mul_of_pos_right #[rhs, hu]]
    return (prf', ← mkAppM ``HMul.hMul #[rhs, u])

/-- Build a proof of `∏ lhs ≤ ∏ rhs` from factorwise `≤` proofs and positivity proofs for any
unmatched RHS factors. -/
private def mkMatchedProdLe (matched : Array (Expr × Expr × Expr))
    (unmatched : Array (Expr × Expr)) : MetaM Expr := do
  let acc ← matched.foldlM (start := 1) (init := matched[0]!.2.2) fun acc m =>
    mkAppM ``Nat.mul_le_mul #[acc, m.2.2]
  if unmatched.isEmpty then return acc
  chainPosMul acc (← mkNatProd (matched.map (·.2.1))) unmatched

/-- Stage 3 heartbeat cap (in thousands) for `grind only` on the cleaned arithmetic context. -/
private def stage3GrindBudget : ℕ := 40000

/-- Stage 3 helper: self-dominance and positive-factor projections for one hyp factor list. -/
@[noinline]
private def addHypMulFacts (startHb : ℕ) (pool : IO.Ref FactPool) (linList : List Expr)
    (gs : Array Expr) : MetaM Unit := do
  if gs.size == 2 && gs[0]! == gs[1]! then
    tryPush pool (pure (mkApp (mkConst ``Nat.le_mul_self) gs[0]!))
  for i in [:gs.size] do
    let g := gs[i]!
    let prodRest ← mkNatProd (gs.eraseIdx! i)
    let binRight := i == 1 && gs.size == 2
    if let some h2 ← proveNatLe? startHb linList (mkNatLit 2) g then
      let lem := if binRight then ``Nat.mul_le_mul_left else ``Nat.mul_le_mul_right
      tryPush pool (mkAppM lem #[prodRest, h2])
    else if let some h1 ← proveNatLe? startHb linList (mkNatLit 1) g then
      let lem := if binRight then ``Nat.le_mul_of_pos_right else ``Nat.le_mul_of_pos_left
      tryPush pool (mkAppM lem #[prodRest, h1])
  if gs.size ≥ 3 then
    let posProofs ← gs.mapM fun g => proveNatLe? startHb linList (mkNatLit 1) g
    for i in [:gs.size] do
      let mut restPos : Array (Expr × Expr) := #[]
      let mut allPos := true
      for j in [:gs.size] do
        if j == i then continue
        let some hj := posProofs[j]! | allPos := false; break
        restPos := restPos.push (gs[j]!, hj)
      if allPos then
        tryPush pool (chainPosMul (mkApp (mkConst ``Nat.le_refl) gs[i]!) gs[i]! restPos)

/-- Stage 3 helper: pairwise factor-list monotonicity `∏ fs ≤ ∏ gs` with strict-stride upgrade. -/
@[noinline]
private def addPairwiseMulFact (startHb : ℕ) (pool : IO.Ref FactPool) (linList : List Expr)
    (fs gs : Array Expr) : MetaM Unit := do
  if fs.size > gs.size then return
  let some (matched, rest) ← matchFactors startHb linList fs gs | return
  unless matched.any (fun (f, g, _) => f != g) || !rest.isEmpty do return
  let mut unmatchedProofs : Array (Expr × Expr) := #[]
  for u in rest do
    let some hu ← proveNatLe? startHb linList (mkNatLit 1) u | return
    unmatchedProofs := unmatchedProofs.push (u, hu)
  tryRun do
    pushFact pool (← mkMatchedProdLe matched unmatchedProofs)
    if unmatchedProofs.isEmpty then
      for k in [:matched.size] do
        let (f, g, _) := matched[k]!
        if f == g then continue
        let fSucc ← natAdd2 f (mkNatLit 1)
        if let some hstrict ← proveNatLe? startHb linList fSucc g then
          let hup ← mkMatchedProdLe (matched.set! k (fSucc, g, hstrict)) #[]
          pushFact pool hup
          if matched.size == 2 && k == 0 then
            let eqAdd := mkApp2 (mkConst ``Nat.add_one_mul) f matched[1]!.1
            let hlin ← mkAppM ``Nat.le_trans
              #[← mkAppM ``Nat.le_of_eq #[← mkAppM ``Eq.symm #[eqAdd]], hup]
            pushFact pool hlin
          break

/-- Build Stage 3 `ℕ` product-dominance facts from `target` and the current arithmetic context, or
return `none` when no nonlinear arithmetic term appears in the goal or arithmetic context. -/
@[noinline]
private def mulDominanceFacts? (baseHyps domHyps : Array Hypothesis) (target : Expr) :
    MetaM (Option (Array Hypothesis)) := do
  let mut targetRoots : Array Expr := #[target]
  let mut hypRoots : Array Expr := #[]
  let mut linProofs : Array Expr := #[]
  for h in baseHyps ++ domHyps do
    hypRoots := hypRoots.push h.type
    if !h.type.isForall then
      linProofs := linProofs.push (← mkExpectedTypeHint h.value h.type)
  let (targetRoots', hypRoots', linProofs') ←
    (← getLCtx).foldlM (init := (targetRoots, hypRoots, linProofs)) fun (tR, hR, lP) d => do
      if d.isImplementationDetail then return (tR, hR, lP)
      let ty ← instantiateMVars d.type
      let mut tR := tR
      let mut hR := hR
      let mut lP := lP
      if let some v := d.value? then
        let v ← instantiateMVars v
        if exprSmall v 128 then
          if (target.find? (· == d.toExpr)).isSome then tR := tR.push v
          if hR.any (fun r => (r.find? (· == d.toExpr)).isSome) then hR := hR.push v
      if ← isProp ty then
        if isSimpleArithProp ty && exprSmall ty 160 && !baseHyps.any (·.value == d.toExpr) then
          hR := hR.push ty
          lP := lP.push d.toExpr
      return (tR, hR, lP)
  unless targetRoots'.any hasNonlinearArith || hypRoots'.any hasNonlinearArith do
    return none
  let startHb ← IO.getNumHeartbeats
  let pool ← IO.mkRef ({} : FactPool)
  let linList := linProofs'.toList
  let lhsFactors ← collectMulFactors targetRoots' (includeConstMul := true)
  let hypFactors ← collectMulFactors hypRoots' (includeConstMul := false)
  for gs in hypFactors do
    if (← pool.get).facts.size ≥ 48 then break
    unless ← underBudget startHb do break
    addHypMulFacts startHb pool linList gs
  for fs in lhsFactors do
    for gs in hypFactors do
      if (← pool.get).facts.size ≥ 48 then break
      unless ← underBudget startHb do break
      addPairwiseMulFact startHb pool linList fs gs
  return some (← pool.get).facts

/-- Run `grind only` on `g` after clearing unrelated non-arithmetic `Prop` hypotheses, bounded by
`stage3GrindBudget` heartbeats and catching runtime/heartbeat exceptions cleanly. -/
private def tryCleanGrindOnly (g : MVarId) (keepFVars : Array FVarId) : TacticM Bool := do
  let saved ← saveState
  let restore : TacticM Bool := do saved.restore; return false
  let attempt : TacticM Bool := g.withContext do
    let mut toClear : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet || keepFVars.contains d.fvarId then continue
      if ← isProp d.type then
        let ty ← instantiateMVars d.type
        if !(isSimpleArithProp ty && exprSmall ty 160) then
          toClear := toClear.push d.fvarId
    let gClean ← g.tryClearMany toClear
    withCurrHeartbeats <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats := stage3GrindBudget * 1000 }) do
        let gs ← withoutRecover (evalTacticAt (← `(tactic| grind only)) gClean)
        return gs.isEmpty
  let ok ← tryCatchRuntimeEx (try attempt catch _ => restore) fun _ => restore
  unless ok do saved.restore
  return ok

/-- Lightweight dominance facts extracted solely from `target` for the `reduceFits` simproc. -/
@[noinline]
private def quickTargetFacts (target : Expr) : MetaM (Array Expr) := do
  let acc ← IO.mkRef (#[] : Array Expr)
  let tryAdd (act : MetaM Expr) : MetaM Unit := tryRun do acc.modify (·.push (← act))
  let_expr Cslib.WordRAM.Fits w v := target | return #[]
  forEachExpr v fun t => do
    if t.hasLooseBVars then return
    if let some (a, b) := natDivArgs? t then
      tryAdd (mkAppM ``Nat.div_le_self #[a, b])
    if let some (a, b) := natModArgs? t then
      tryAdd (mkAppM ``Nat.mod_le #[a, b])
      if isPowerOfTwo b then
        let_expr HPow.hPow _ _ _ _ _ k := b | pure ()
        tryAdd (mkAppM ``Nat.mod_lt #[a, mkApp (mkConst ``Nat.two_pow_pos) k])
      else if let some c := natLit? b then
        if c > 0 then
          tryAdd do
            let posProp ← natLt (mkNatLit 0) b
            mkAppM ``Nat.mod_lt #[a, ← mkDecideProof posProp]
    if let some (a, b) := natAndArgs? t then
      tryAdd (mkAppOptM ``Nat.and_le_left #[some a, some b])
      tryAdd (mkAppOptM ``Nat.and_le_right #[some a, some b])
    if let some (a, k) := natShiftRightArgs? t then
      tryAdd (mkAppM ``Nat.shiftRight_le #[a, k])
  if v == w then
    tryAdd (mkAppOptM ``Nat.lt_two_pow_self #[some w])
  if v.isAppOfArity ``Bool.toNat 1 then
    tryAdd (pure (mkApp (mkConst ``Bool.toNat_le) (v.getArg! 0)))
  acc.get

/-- The most hypotheses that mention `Fits` for which `prove?` tries `omega`. Beyond it, as in
proofs that state one generated fact per written value, `prove?` only looks for a hypothesis of the
same statement: `omega` over many large facts, once per value written, would cost more than the
statements save. -/
private def maxFacts : ℕ := 16

/-- The heartbeats `prove?` may spend on one bound, in thousands, as for `maxHeartbeats`: a bound
that `omega` does not settle quickly, for instance through case splits on divisions, is left to
the given simp lemmas rather than slowing every evaluation, which may try hundreds of bounds. -/
private def maxHeartbeats : ℕ := 200

/-- A proof of the word-size bound `target` by `omega` from the hypotheses that mention `Fits`
and target-only dominance facts, or `none`. -/
def prove? (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  unless isWordBound target.cleanupAnnotations do return none
  let target' := target.cleanupAnnotations
  let exact? ← (← getLCtx).findDeclRevM? fun d => do
    if d.isImplementationDetail then return none
    let eq := (← instantiateMVars d.type).cleanupAnnotations == target'
    return if eq then some d.toExpr else none
  if exact?.isSome then return exact?
  match_expr target' with
  | Cslib.WordRAM.Fits w v =>
    match_expr v with
    | Cslib.WordRAM.Data.regs _ x i =>
      for (hb, w', xb) in ← collectBoundedHyps do
        if w' == w && xb == x then
          return some (mkApp (← mkAppM ``And.left #[hb]) i)
    | Cslib.WordRAM.Data.mem _ x a =>
      for (hb, w', xb) in ← collectBoundedHyps do
        if w' == w && xb == x then
          return some (mkApp (← mkAppM ``And.right #[hb]) a)
    | _ => pure ()
  | _ => pure ()
  let count ← (← getLCtx).foldlM (init := 0) fun n d =>
    return if !d.isImplementationDetail && mentionsWordFits d.type then n + 1 else n
  let extra ← quickTargetFacts target'
  if (count == 0 && extra.isEmpty) || count > maxFacts then return none
  let facts ← fitsHypotheses (includeSigned := false)
  let unfolded ← unfoldFits target
  let proofs ← facts.mapM fun h => mkExpectedTypeHint h.value h.type
  let some prf ← proveOmega? maxHeartbeats (proofs ++ extra).toList unfolded | return none
  return some (← mkExpectedTypeHint prf target)

/-- Rewrite a word-size bound `Fits w v` to `True` when `prove?` proves it. -/
private def reduceFitsStep : Simp.Simproc := fun e => do
  unless e.isAppOfArity ``Cslib.WordRAM.Fits 2 do return .continue
  let some h ← prove? e | return .continue
  return .done { expr := mkConst ``True, proof? := some (← mkEqTrue h) }

/-- `fits` proves a word-size bound `Fits w v`, `v < 2 ^ w`, or `GenericRAM.Signed.Fits w z`, by
linear arithmetic. It unfolds `Fits` in the goal and in each hypothesis that mentions it, and runs
`omega`; hypotheses are found by their statements, whatever their names.

When the direct linear attempt cannot close the bound, `fits` injects bounded dominance facts for
subexpressions present in the goal and arithmetic context (`Nat.div_le_self`, `Nat.mod_le`,
`Nat.mod_lt`, `Nat.and_le_left`/`right`, `Nat.shiftRight_le`, `Nat.one_shiftLeft`, bottom-up
`^^^`/`|||`/`<<<`/`*` bounds including `a <<< s + 2 ^ s ≤ 2 ^ w`, `Nat.lt_two_pow_self`,
power-of-two monotonicity, `Bool.toNat_le`, `Fin.isLt`, `Data.Bounded` reads, and
`Memory.WellFormed` frontier/read bounds), then retries `omega`. When multiplication or small powers
(`^ 2`..`^ 4`) appear and Stage 2 still cannot close the bound, a third stage adds `ℕ`
product-monotonicity facts (`Nat.le_mul_self`, positive-factor projections, and pairwise
factor-list bounds with strict-stride tightening), retries `omega`, and finally tries a
heartbeat-bounded `grind only` on the cleaned arithmetic context.

* `fits [h₁, h₂]` also uses the statements of the terms `h₁` and `h₂`, unfolded likewise, for
  facts `omega` cannot derive, such as bounds on products.

It fails on a goal that is not a word-size bound, for which plain `omega` is the right call.

`fits` unfolds `Fits` only. Use `wram_omega` for a word-size bound that needs definitions tagged
`@[wram_arith]` unfolded, such as `Fits w (keysBase base n + i)` from `Fits w (base + space n)`,
and for a goal of another shape that follows from hypotheses `Fits w v`. -/
syntax (name := fits) "fits" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| fits $[[$terms,*]]?) => focus <| withMainContext do
    let g ← getMainGoal
    let target ← instantiateMVars (← g.getType)
    unless isWordBound target.cleanupAnnotations do
      throwError "fits: the goal is not a word-size bound `Fits w v` or `v < 2 ^ w`; use \
        `omega` for other arithmetic.{indentExpr target}"
    let mut baseFacts ← fitsHypotheses
    let found := baseFacts.size
    for t in (terms.map (·.getElems)).getD #[] do
      let e ← elabTerm t none
      let type ← unfoldFits (← instantiateMVars (← inferType e))
      baseFacts := baseFacts.push { userName := `this, type, value := e }
    let targetUnfolded ← unfoldFits target
    -- Stage 1: fast linear path (zero preprocessing overhead on simple bounds).
    let s1 ← saveState
    let fastFacts := baseFacts ++ (← powerFacts (baseFacts.map (·.type) |>.push targetUnfolded))
    let g1 ← g.replaceTargetDefEq targetUnfolded
    let (_, g1) ← g1.assertHypotheses fastFacts
    replaceMainGoal [g1]
    try
      evalTactic (← `(tactic| omega))
      return
    catch _ =>
      s1.restore
    -- Stage 2: inject targeted dominance facts for subexpressions in the goal and context.
    let domFacts ← dominanceFacts baseFacts targetUnfolded
    let allFacts := baseFacts ++ domFacts
    let g2 ← g.replaceTargetDefEq targetUnfolded
    let (allFVars, g2) ← g2.assertHypotheses allFacts
    replaceMainGoal [g2]
    try
      evalTactic (← `(tactic| omega))
    catch ex =>
      -- Stage 3: nonlinear `ℕ` product dominance + `omega` / cleaned `grind only` fallback.
      let s3 ← saveState
      if let some mulFacts ← g.withContext <|
          mulDominanceFacts? baseFacts domFacts targetUnfolded then
        let (mulFVars, g3) ←
          if mulFacts.isEmpty then pure (#[], g2) else g2.assertHypotheses mulFacts
        replaceMainGoal [g3]
        if !mulFacts.isEmpty then
          if (← try evalTactic (← `(tactic| omega)); pure true catch _ => pure false) then return
        if ← tryCleanGrindOnly g3 (allFVars ++ mulFVars) then return
        s3.restore
      let foundMsg := if found == 0 then m!"There is no hypothesis `Fits w v` in context."
        else m!"Hypotheses that mention `Fits`: {found}."
      throwError "fits: `omega` could not prove the bound. {foundMsg} Products are atoms, so give \
        bounds on them with `fits [h]`.\n{g2}\n{ex.toMessageData}"

end Cslib.Tactic.Fits

end

public section

namespace Cslib.WordRAM

/-- `simp` procedure that rewrites a word-size bound `Fits w v` to `True` when `omega` proves it
from the hypotheses `Fits w' v'` in context and target-only dominance facts. `ram_eval` and
`ram_exact_eval` use it to decide which written values fit a word. -/
simproc_decl reduceFits (Fits _ _) := Cslib.Tactic.Fits.reduceFitsStep

end Cslib.WordRAM

end
