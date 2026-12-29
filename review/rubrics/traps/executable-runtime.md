# Trap card: Executable and computable runtime blowups

Load this card from trusted `main` when authoring or reviewing **executable implementations,
checkers, deciders, `#eval`/`decide` witnesses, or compiled CLI tools** under
`CslibFrontier/Algorithms/`, `CslibFrontier/Computability/`, `CslibFrontier/DataStructure/`,
`CslibFrontier/Crypto/`, or `CslibFrontier/Logics/`. Read alongside
[review/rubrics/proof-and-automation.md](../proof-and-automation.md).

**Scope (avoid false positives on pure math specs):** This card applies only to computable `def`s
intended to execute under Lean's strict call-by-value runtime (tests, `decide`, `#eval`, or
`lake exe` binaries). Pure mathematical specifications that are never executed (for example
`Function.iterate`, `Function.update`, or fixed-arity `Fin.cons` in game-theory, logic, or
probability definitions) are out of scope here; at most leave an optional non-blocking note if
future execution is likely.

1. **Recursive `Fin.cons` over `Fin n -> α`:** Building `Fin n -> α` recursively with `Fin.cons`
   compiles through `Fin.cases` / `Fin.induction` and re-evaluates prefixes on every lookup
   (`Theta(2^n)` or worse). Materialize into `Array`, `Vector`, or `List` or compute directly by
   index.
2. **Unmemoized `Function.iterate`, `Function.update`, and closure stacking:** Repeatedly wrapping
   functions with `f^[k]`, recursive `Function.update`, or `Fin`/`List.foldl` over function types
   stacks unevaluated closures whose evaluation cost blows up exponentially in depth. Materialize
   intermediate state tables (`Array`/`Vector`) per step.
3. **Strict-CBV `List.rec` and un-`let`-bound duplicate calls:** `List.rec` evaluates both branch
   arguments eagerly; prefer structural pattern matching. Never repeat an expensive recursive or
   helper call twice in the same expression branch (for example `if check (solve g) then some
   (solve g)` or `f n p ||| (f n p <<< k)`) without a `let` binding.
4. **Unreduced bignum exponentiation (`a ^ e % m` and `Nat.powMod a (2 ^ k) p`):** Evaluating
   `a ^ e % m` with a symbolic exponent `e`, or passing `2 ^ (m - k)` into `Nat.powMod`,
   allocates huge intermediate integers before reduction. Use `Nat.powMod a e m` or repeated
   squaring modulo `p`.
5. **LCNF arity-lifting on `Fin n -> α` / `Matrix (Fin n) ...`:** A `let x := expensive ...`
   placed before a trailing `fun i => ...` or `Matrix.of fun i j => ...` can be arity-lifted by
   the Lean 4 compiler so `x` is recomputed on every coordinate lookup. Likewise, calling
   `Finset.sort` inside an index function re-sorts the set per lookup. Materialize into a table or
   array before indexing.
6. **Linked-list random indexing and snoc inside loops:** Avoid `xs.getD i` or `xs[i]?` inside
   nested `List.range` loops, linear `findIdx`/`idxOf`/`lookup`/`eraseDups` inside recursive list
   traversals, or `acc ++ [x]` inside recursive accumulators; use `Array` for random access and
   reverse-cons (`x :: acc`) for linear accumulation.
