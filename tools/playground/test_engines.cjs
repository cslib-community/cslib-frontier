// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// Zero-dependency differential test suite for all five playground JS mirrors.
"use strict";

const assert = require("node:assert/strict");
const SQL = require("./site/sql.js");
const Red = require("./site/reductions.js");
const SAT = require("./site/sat.js");
const CM = require("./site/streaming.js");
const GS = require("./site/matching.js");
const Snip = require("./site/lean_snippets.js");

let passed = 0;
function test(name, fn) {
  fn();
  passed++;
}

// ============================================================================================
// 1. SQL Engine — Kleene 3VL, Scalar Ops, Bag Semantics, JoinSize, Verified & Unsound Rewrites
// ============================================================================================

test("SQL: Kleene 3-valued truth tables, De Morgan, Kleene law, and failure of LEM", () => {
  const V = SQL.TRUTH_VALUES;
  // Linear order: and = min, or = max; involution + De Morgan + Kleene law
  for (const a of V) {
    assert.equal(SQL.truthNot(SQL.truthNot(a)), a);
    assert.equal(SQL.truthOr(a, "false"), a);
    assert.equal(SQL.truthAnd(a, "true"), a);
    assert.equal(SQL.truthOr(a, "true"), "true");
    assert.equal(SQL.truthAnd(a, "false"), "false");
    for (const b of V) {
      assert.equal(SQL.truthAnd(a, b), SQL.truthAnd(b, a));
      assert.equal(SQL.truthOr(a, b), SQL.truthOr(b, a));
      assert.equal(SQL.truthNot(SQL.truthAnd(a, b)), SQL.truthOr(SQL.truthNot(a), SQL.truthNot(b)));
      assert.equal(SQL.truthNot(SQL.truthOr(a, b)), SQL.truthAnd(SQL.truthNot(a), SQL.truthNot(b)));
      // Kleene's law: a ⊓ ¬a ≤ b ⊔ ¬b
      assert.ok(SQL.truthRank(SQL.truthAnd(a, SQL.truthNot(a))) <=
        SQL.truthRank(SQL.truthOr(b, SQL.truthNot(b))));
    }
  }
  // Excluded middle & non-contradiction fail on unknown (Truth.unknown_sup_not_unknown)
  assert.equal(SQL.truthOr("unknown", SQL.truthNot("unknown")), "unknown");
  assert.equal(SQL.truthAnd("unknown", SQL.truthNot("unknown")), "unknown");
  assert.equal(SQL.truthIsTrue("true"), true);
  assert.equal(SQL.truthIsTrue("unknown"), false);
  assert.equal(SQL.truthIsTrue("false"), false);
});

test("SQL: strict scalar operators, NULL propagation, division truncation, and inList", () => {
  // NULL / 0 = NULL, 1 / 0 = divisionByZero, NULL + 'a' = typeMismatch (Scalar.lean)
  assert.deepEqual(SQL.evalBinOp({ kind: "arith", op: "div" }, null, SQL.vInt(0n)), { ok: true, val: null });
  assert.deepEqual(SQL.evalBinOp({ kind: "arith", op: "div" }, SQL.vInt(1n), SQL.vInt(0n)),
    { ok: false, err: "divisionByZero" });
  assert.deepEqual(SQL.evalBinOp({ kind: "arith", op: "add" }, null, SQL.vText("a")),
    { ok: false, err: "typeMismatch" });
  // Truncation toward zero & dividend-sign remainder (Int.tdiv / Int.tmod)
  assert.deepEqual(SQL.evalArith("div", -7n, 3n), { ok: true, val: -2n });
  assert.deepEqual(SQL.evalArith("mod", -7n, 3n), { ok: true, val: -1n });
  // Comparisons: NULL = NULL -> unknown (none datum); negate & swap laws
  const sampleDatums = [null, SQL.vInt(-1n), SQL.vInt(0n), SQL.vInt(1n), SQL.vText("a"), SQL.vBool(false)];
  for (const op of Object.keys(SQL.CMP_NEGATE)) {
    for (const a of sampleDatums) {
      for (const b of sampleDatums) {
        const neg = SQL.evalBinOp({ kind: "cmp", op: SQL.CMP_NEGATE[op] }, a, b);
        const raw = SQL.evalBinOp({ kind: "cmp", op }, a, b);
        const thenNot = raw.ok ? SQL.evalUnOp("not", raw.val) : raw;
        assert.deepEqual(neg, thenNot);
        assert.deepEqual(
          SQL.evalBinOp({ kind: "cmp", op: SQL.CMP_SWAP[op] }, b, a),
          raw
        );
      }
    }
  }
  // Three-valued inList (Datum.inList_eq_ok)
  assert.deepEqual(SQL.datumInList(null, []), { ok: true, val: "false" }); // NULL IN () = FALSE!
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(1n), null]), { ok: true, val: "true" });
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(2n), null]), { ok: true, val: "unknown" });
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(2n), SQL.vInt(3n)]), { ok: true, val: "false" });
  // Strict even after early TRUE match: 1 IN (1, 'a') = typeMismatch
  assert.deepEqual(SQL.datumInList(SQL.vInt(1n), [SQL.vInt(1n), SQL.vText("a")]),
    { ok: false, err: "typeMismatch" });
});

test("SQL: exact guide/CslibFrontierGuide/SQL.lean examples & JoinSize theorem", () => {
  const S = SQL.DEFAULT_SCHEMA;
  const D = SQL.defaultDb();
  assert.equal(SQL.dbConforms(S, D), true);

  // WHERE dept <> 1 -> [] (cy dropped because unknown!)
  const r1 = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT * FROM emp WHERE dept <> 1"));
  assert.equal(r1.ok, true);
  assert.equal(r1.val.length, 0);

  // WHERE dept IS NULL -> [('cy', NULL)]
  const r2 = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT * FROM emp WHERE dept IS NULL"));
  assert.equal(r2.ok, true);
  assert.equal(r2.val.length, 1);
  assert.equal(r2.val[0][0].val, "cy");
  assert.equal(r2.val[0][1], null);

  // SELECT dept / 0 FROM emp -> divisionByZero
  const r3 = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT dept / 0 FROM emp"));
  assert.deepEqual(r3, { ok: false, err: "divisionByZero" });

  // CASE is non-strict in untaken branch!
  const rCase = SQL.evalQuery(S, D, SQL.parseSQL(S, "SELECT CASE WHEN TRUE THEN 42 ELSE 1 / 0 END FROM emp"));
  assert.equal(rCase.ok, true);
  assert.equal(rCase.val.length, 4);

  // emp JOIN dept ON emp.dept = dept.id -> 6 rows, matching joinSize = 6 (not 7!)
  const qJoin = SQL.parseSQL(S, "SELECT * FROM emp JOIN dept ON emp.dept = dept.id");
  const tr = SQL.evalQueryWithTrace(S, D, qJoin);
  assert.equal(tr.result.ok, true);
  assert.equal(tr.result.val.length, 6);
  assert.equal(tr.joinInfo.joinSizeNonNull, 6);
  assert.equal(tr.joinInfo.joinSizeWithNull, 7);
  assert.equal(tr.joinInfo.nullWouldInflate, true);

  // Self-join = F2 = 3^2 = 9
  const qSelf = SQL.parseSQL(S, "SELECT e1.name, e2.name FROM emp e1 JOIN emp e2 ON e1.dept = e2.dept");
  const rSelf = SQL.evalQuery(S, D, qSelf);
  assert.equal(rSelf.ok, true);
  assert.equal(rSelf.val.length, 9);

  // DISTINCT keeps last copy and equates NULL with NULL
  const qDist = SQL.parseSQL(S, "SELECT DISTINCT * FROM emp");
  const rDist = SQL.evalQuery(S, D, qDist);
  assert.equal(rDist.ok, true);
  assert.equal(rDist.val.length, 3);
  assert.equal(rDist.val[2][0].val, "ann"); // Mathlib List.dedup keeps last occurrence
});

test("SQL: Query.simplify and all REWRITE_RULES verified + unsound counterexamples caught", () => {
  const S = SQL.DEFAULT_SCHEMA;
  // Every preset parses, simplifies cleanly, and satisfies Query.equiv_simplify (.ordered)!
  for (const p of SQL.PRESETS) {
    const q = SQL.parseSQL(S, p.sql);
    const qs = SQL.simplifyQuery(S, q);
    const cex = SQL.findCounterexample(S, q, qs, "ordered");
    assert.equal(cex.found, false, `Query.simplify broke ordered equiv on preset ${p.id}`);
  }
  // Unsafe WHERE merge must be blocked by divSafe in Query.simplify!
  const qUnsafe = SQL.parseSQL(S, "SELECT * FROM (SELECT * FROM emp WHERE dept <> 0) WHERE 10 / dept > 2");
  const qUnsafeSimp = SQL.simplifyQuery(S, qUnsafe);
  assert.equal(SQL.findCounterexample(S, qUnsafe, qUnsafeSimp, "ordered").found, false);

  // Every sound rule in REWRITE_RULES has 0 counterexamples; every unsound rule finds one!
  for (const rule of SQL.REWRITE_RULES) {
    const q1 = SQL.parseSQL(S, rule.beforeSql);
    const q2 = SQL.parseSQL(S, rule.afterSql);
    const cex = SQL.findCounterexample(S, q1, q2, rule.level);
    if (rule.sound) {
      assert.equal(cex.found, false, `Sound rule ${rule.id} had unexpected counterexample`);
    } else {
      assert.equal(cex.found, true, `Unsound rule ${rule.id} failed to produce a counterexample`);
      // Double-check the returned witness really distinguishes q1 and q2!
      assert.equal(SQL.dbConforms(S, cex.db), true);
      assert.equal(
        SQL.relAt(rule.level, SQL.evalQuery(S, cex.db, q1), SQL.evalQuery(S, cex.db, q2)),
        false
      );
    }
  }
});

// ============================================================================================
// 2. Reductions Engine — 3SAT ↔ k-Clique ↔ IndependentSet ↔ VertexCover & TM Encodings
// ============================================================================================

test("Reductions: exact Turing.MultiTapeTM bit encodings match NPCompleteness guide", () => {
  assert.deepEqual(Red.encNat(0), []);
  assert.deepEqual(Red.encNat(5), [true, false, true]);
  assert.deepEqual(
    Red.encPair(Red.encNat, Red.encBool)([5, true]),
    [true, true, true, false, true, true, false, true]
  );
  // frame / unframe round-trip + injectivity of Nat.pair
  for (let a = 0; a < 10; a++) {
    for (let b = 0; b < 10; b++) {
      assert.deepEqual(Red.natUnpair(Red.natPair(a, b)), [a, b]);
    }
    const w = Red.encNat(a);
    const fr = Red.frame(w);
    assert.equal(fr.length, 2 * w.length + 1);
    const uf = Red.unframe(fr.concat([true, false, true]));
    assert.deepEqual(uf.word, w);
    assert.equal(uf.next, fr.length);
  }
  // Exact bit-length shortcut equals materialized bit array length
  const phi = Red.parseFormula(Red.PRESETS[0].formula);
  const red = Red.compileReduction(phi);
  assert.equal(Red.encSizedGraph(red.indepInst).length, red.encoding.indepLen);
  assert.equal(Red.encSizedGraph(red.cliqueInst).length, red.encoding.cliqueLen);
  assert.equal(Red.encSizedGraph(red.vcInst).length, red.encoding.vcLen);
});

test("Reductions: exhaustive forward & backward soundness across 3-CNFs and all vertex subsets", () => {
  // Check all presets plus systematic SAT & UNSAT formulas (including unit and duplicate-lit clauses)
  const extraFormulas = [
    "(x1)",
    "(x1) ∧ (¬x1)",
    "(x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ x2) ∧ (¬x2 ∨ x3) ∧ (¬x3)",
    "(x1 ∨ ¬x1) ∧ (x2 ∨ ¬x3) ∧ (¬x2 ∨ x3)",
    "(x1 ∨ x2) ∧ (¬x1 ∨ x2) ∧ (x1 ∨ ¬x2) ∧ (¬x1 ∨ ¬x2)",
    "(x1 ∨ x2 ∨ x3) ∧ (¬x1 ∨ ¬x2 ∨ ¬x3)",
  ];
  const all = Red.PRESETS.map((p) => p.formula).concat(extraFormulas);

  for (const fStr of all) {
    const phi = Red.parseFormula(fStr);
    const red = Red.compileReduction(phi);
    const opt = Red.analyzeOptimum(red);

    // Exhaustively check EVERY subset S ⊆ V (when |V| <= 12) for exact clique / IS / VC / SAT equivalence!
    if (red.n <= 12) {
      let maxFoundClique = 0;
      let minFoundVC = Infinity;
      const total = 1 << red.n;
      for (let mask = 0; mask < total; mask++) {
        const sel = [];
        for (let i = 0; i < red.n; i++) if ((mask >> i) & 1) sel.push(i);
        const chk = Red.verifySelection(red, sel);
        // Clique in G_Clique iff complement V \ S is a valid vertex cover of G_IS
        assert.equal(chk.isClique, chk.isValidCover);
        if (chk.isClique) {
          if (sel.length > maxFoundClique) maxFoundClique = sel.length;
          if (chk.cover.length < minFoundVC) minFoundVC = chk.cover.length;
          // SAT.exists_card_add_countUnsat_le: |S| <= satCount(extractedAssignment)!
          assert.ok(sel.length <= chk.satCount);
          if (sel.length === red.k) {
            assert.equal(chk.isKClique, true);
            assert.equal(chk.isTargetCover, true);
            assert.equal(Red.evalCNF(chk.extractedAssignment, phi), true);
            assert.equal(opt.satisfiable, true);
          }
        }
      }
      // SAT.le_indepNum_toIndependentSet_iff & Graph.vertexCoverNum_eq_card_sub_indepNum
      assert.equal(maxFoundClique, opt.maxClique);
      assert.equal(minFoundVC, red.n - opt.maxClique);
      assert.equal(maxFoundClique === red.k, opt.satisfiable);
      assert.equal(minFoundVC <= red.vcTarget, opt.satisfiable);
    }

    // Forward witness completeness when satisfiable
    if (opt.satisfiable) {
      const fw = Red.witnessFromAssignment(red, opt.bestSigma);
      assert.equal(fw.isFullWitness, true);
      const chk = Red.verifySelection(red, fw.cliqueIndices);
      assert.equal(chk.isKClique, true);
      assert.equal(chk.isTargetCover, true);
      assert.equal(Red.evalCNF(chk.extractedAssignment, phi), true);
    }
  }
});

// ============================================================================================
// 3. CDCL + Independent LRAT Checker — Soundness, Presets, Random 3-CNFs, and Tampering
// ============================================================================================

test("SAT/LRAT: every curated preset solves and passes independent model or LRAT verification", () => {
  const expected = {
    "php-3-2": "UNSAT",
    "k4-3col": "UNSAT",
    "petersen-3col": "SAT",
    "tseitin-k4": "UNSAT",
    "php-4-3": "UNSAT",
    "logic-puzzle": "SAT",
  };
  let sawDeletion = false;
  for (const p of SAT.PRESETS) {
    const cnf = SAT.parseDIMACS(p.dimacs);
    const res = SAT.solveCDCL(cnf, { deleteThreshold: 4 });
    assert.equal(res.status, expected[p.id], `Preset ${p.id} wrong status`);
    if (res.status === "SAT") {
      const mc = SAT.verifyModel(cnf.clauses, res.model);
      assert.equal(mc.valid, true, `Preset ${p.id} invalid SAT model`);
    } else {
      // Round-trip through LRAT text serialization & parseLRAT, then verify independently!
      const parsedActions = SAT.parseLRAT(res.lratText);
      if (parsedActions.some((a) => a.kind === "del")) sawDeletion = true;
      const verdict = SAT.checkLRAT(cnf, parsedActions);
      assert.equal(verdict.accepted, true, `Preset ${p.id} LRAT rejected: ${verdict.reason}`);

      // Every tamper function MUST cause the independent LRAT checker to reject!
      for (const [label, fn] of [
        ["dropHint", SAT.tamperDropHint],
        ["strengthenClause", SAT.tamperStrengthenClause],
        ["prematureDelete", SAT.tamperPrematureDelete],
      ]) {
        const tampered = fn(res.lratText);
        const tv = SAT.checkLRAT(cnf, SAT.parseLRAT(tampered));
        assert.equal(tv.accepted, false, `Tampered (${label}) LRAT wrongly accepted on ${p.id}`);
      }
    }
  }
  assert.equal(sawDeletion, true, "Expected PHP(4,3) to exercise certified LRAT deletion steps");
});

test("SAT/LRAT: differential check across 60 random 3-CNFs + edge cases (level-0 units, tautologies)", () => {
  // Deterministic PRNG for 60 random 3-CNFs around the phase transition (6 vars, 26 clauses)
  let s = 1234567;
  const rand = () => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return s / 4294967296; };
  let satN = 0, unsatN = 0;

  for (let t = 0; t < 60; t++) {
    const nVars = 6, nClauses = 22 + (t % 10);
    const clauses = [];
    // Inject unit clauses in half the trials to exercise level-0 hint collection thoroughly!
    if (t % 2 === 0) clauses.push([rand() < 0.5 ? 1 : -1]);
    for (let c = 0; c < nClauses; c++) {
      const lits = [];
      for (let k = 0; k < 3; k++) {
        const v = 1 + Math.floor(rand() * nVars);
        lits.push(rand() < 0.5 ? v : -v);
      }
      clauses.push(lits);
    }
    const cnf = { numVars: nVars, clauses };
    const res = SAT.solveCDCL(cnf, { deleteThreshold: 4 });

    // Brute-force truth table oracle on 6 variables!
    let bruteSat = false;
    for (let mask = 0; mask < (1 << nVars); mask++) {
      const ok = clauses.every((cl) =>
        cl.some((l) => Boolean((mask >> (Math.abs(l) - 1)) & 1) === (l > 0)));
      if (ok) { bruteSat = true; break; }
    }
    assert.equal(res.status === "SAT", bruteSat, `Trial ${t}: CDCL disagreed with truth table`);
    if (res.status === "SAT") {
      satN++;
      assert.equal(SAT.verifyModel(clauses, res.model).valid, true);
    } else {
      unsatN++;
      const chk = SAT.checkLRAT(cnf, SAT.parseLRAT(res.lratText));
      assert.equal(chk.accepted, true, `Trial ${t} LRAT failed: ${chk.reason}`);
    }
  }
  assert.ok(satN > 10 && unsatN > 10, "Random suite should hit both SAT and UNSAT instances");

  // LRATFast tautological-clause corner case: adding (x1 ∨ ¬x1) marks both polarities false!
  const satFormula = SAT.parseDIMACS("p cnf 2 2\n1 2 0\n-1 2 0");
  const bogusProof = SAT.parseLRAT("3 1 -1 0 1 0\n4 0 1 2 0");
  assert.equal(SAT.checkLRAT(satFormula, bogusProof).accepted, false);
  // Empty certificate must be rejected
  assert.equal(SAT.checkLRAT(satFormula, []).accepted, false);
});

// ============================================================================================
// 4. Count-Min Sketch — Guide Example, No-Underestimation, Merge Homomorphism, Markov Bound
// ============================================================================================

test("Streaming: exact Streaming.lean guide example, no underestimation, merge, and joinSize", () => {
  // Exact guide example: [(0, 2), (1, 3), (2, 5)] -> [[7, 3], [5, 5]], estimates [5, 3, 5, 3]
  const gBank = CM.makeHashBank(2, 2, 1, "guide");
  const gStream = CM.parseStream("0:2, 1:3, 2:5");
  const gTbl = CM.run(2, 2, gBank.hash, gStream);
  assert.deepEqual(gTbl, [[7, 3], [5, 5]]);
  assert.deepEqual(["0", "1", "2", "3"].map((x) => CM.estimate(gBank.hash, gTbl, x)), [5, 3, 5, 3]);
  // Merge law from guide: merge (run [(0,2)]) (run [(1,3),(2,5)]) == run exampleStream
  assert.equal(
    CM.tableEq(
      CM.merge(CM.run(2, 2, gBank.hash, [["0", 2]]), CM.run(2, 2, gBank.hash, [["1", 3], ["2", 5]])),
      gTbl
    ),
    true
  );

  // Check invariants across all presets and widths (power-of-2 indexedHash & non-power-of-2 prime)
  for (const w of [1, 2, 4, 5, 8, 12, 16]) {
    for (const d of [1, 3, 5]) {
      const bank = CM.makeHashBank(d, w, 99 + w * 7 + d);
      assert.equal(bank.isFormalizedMatrix, CM.isPowerOfTwo(w));
      const s = CM.parseStream(CM.PRESETS[0].stream);
      const tbl = CM.run(d, w, bank.hash, s);
      const M = CM.mass(s);
      // Every cell equals exact bucket sum and is <= mass
      for (let r = 0; r < d; r++) {
        let rowSum = 0;
        for (let b = 0; b < w; b++) {
          assert.equal(tbl[r][b], CM.bucket((u) => bank.hash(r, u), s, b));
          assert.ok(tbl[r][b] <= M);
          rowSum += tbl[r][b];
        }
        assert.equal(rowSum, M);
      }
      // bucket_hash_eq_frequency_add_noise & frequency_le_estimate_run
      for (const x of CM.distinctItems(s, ["unseen_token"])) {
        const f = CM.frequency(s, x);
        const est = CM.estimate(bank.hash, tbl, x);
        assert.ok(f <= est);
        for (const row of CM.rowBreakdown(bank.hash, tbl, s, x)) {
          assert.equal(row.counter, row.freq + row.noise);
        }
      }
      // run_append across every split point
      for (let cut = 0; cut <= s.length; cut += 3) {
        const m = CM.merge(
          CM.run(d, w, bank.hash, s.slice(0, cut)),
          CM.run(d, w, bank.hash, s.slice(cut))
        );
        assert.equal(CM.tableEq(m, tbl), true);
      }
      // Sketch join inner product >= exact joinSize
      const s2 = CM.parseStream(CM.PRESETS[0].secondStream);
      const t2 = CM.run(d, w, bank.hash, s2);
      assert.ok(CM.exactJoinSize(s, s2) <= CM.sketchJoinEstimate(tbl, t2));
    }
  }

  // Probabilistic Markov bound check on GF(2) indexedHash (w=8, d=3: delta_two = 1/8 = 0.125)
  const s = CM.parseStream(CM.PRESETS[0].stream);
  const mc = CM.sampleErrorRate(3, 8, s, "cache", 400, 2026);
  assert.ok(mc.rateTwo <= mc.boundTwo + 0.04, `Empirical ${mc.rateTwo} exceeded bound ${mc.boundTwo}`);
  assert.ok(mc.rateEuler <= mc.boundEuler + 0.04);
});

// ============================================================================================
// 5. Gale–Shapley Stable Matching — Stability, Invariant, Proposer/Receiver Optimality, Bound
// ============================================================================================

test("Matching: presets, Inv preservation, proposer/receiver optimality, tight n²-n+1, random markets", () => {
  // Verify tight n²-n+1 = 13 proposal preset!
  const worst = GS.PRESETS.find((p) => p.id === "worst-case-proposals").inst;
  const wRun = GS.runDeferredAcceptance(worst);
  assert.equal(wRun.proposals, 13);
  assert.equal(wRun.maxProposals, 13);
  assert.equal(wRun.rejections, 9);
  assert.equal(wRun.stability.isStable, true);

  // Verify lattice-gap preset has multiple stable matchings with μ_P ≠ μ_R
  const gap = GS.PRESETS.find((p) => p.id === "lattice-gap").inst;
  const gapStable = GS.allStableMatchings(gap);
  assert.ok(gapStable.length >= 3);
  assert.equal(GS.permEq(GS.runDeferredAcceptance(gap).matching, GS.receiverDeferredAcceptance(gap).matching), false);

  // Verify unique-core preset has exactly 1 stable matching and any 2-swap creates a blocking pair!
  const uniq = GS.PRESETS.find((p) => p.id === "unique-core").inst;
  const uStable = GS.allStableMatchings(uniq);
  assert.equal(uStable.length, 1);
  const swapped = uStable[0].slice();
  [swapped[0], swapped[1]] = [swapped[1], swapped[0]];
  assert.equal(GS.inspectAllPairs(uniq, swapped).isStable, false);
  assert.ok(GS.inspectAllPairs(uniq, swapped).blocking.length >= 1);

  // Test all presets + 50 random markets of sizes n = 1..5 against ALL stable matchings!
  let seed = 98765;
  const rnd = () => { seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0; return seed / 4294967296; };
  const randPerm = (n) => {
    const a = Array.from({ length: n }, (_, i) => i);
    for (let i = n - 1; i > 0; i--) {
      const j = Math.floor(rnd() * (i + 1));
      [a[i], a[j]] = [a[j], a[i]];
    }
    return a;
  };

  const instances = GS.PRESETS.map((p) => p.inst);
  for (let t = 0; t < 50; t++) {
    const n = 1 + (t % 5);
    instances.push({
      n,
      propPref: Array.from({ length: n }, () => randPerm(n)),
      recvPref: Array.from({ length: n }, () => randPerm(n)),
    });
  }

  for (const inst of instances) {
    const pRun = GS.runDeferredAcceptance(inst);
    const rRun = GS.receiverDeferredAcceptance(inst);
    // Invariant holds on EVERY single frame!
    for (const fr of pRun.frames) assert.equal(fr.inv.holds, true);
    // Proposal & rejection bounds
    assert.ok(pRun.rejections <= (inst.n - 1) * (inst.n - 1));
    assert.ok(pRun.proposals <= inst.n * inst.n - inst.n + 1);
    // Output is a valid bijection and stable
    assert.equal(GS.isPermutation(pRun.matching, inst.n), true);
    assert.equal(pRun.stability.isStable, true);
    assert.equal(rRun.stability.isStable, true);

    // Exhaustive optimality check against every stable matching ν:
    // propRank(μ_P) <= propRank(ν) <= propRank(μ_R), and recvRank(μ_R) <= recvRank(ν) <= recvRank(μ_P)!
    const all = GS.allStableMatchings(inst);
    assert.ok(all.length >= 1);
    const invP = GS.invertPerm(pRun.matching);
    const invR = GS.invertPerm(rRun.matching);
    for (const nu of all) {
      const invNu = GS.invertPerm(nu);
      for (let p = 0; p < inst.n; p++) {
        assert.ok(GS.propRank(inst, p, pRun.matching[p]) <= GS.propRank(inst, p, nu[p]));
        assert.ok(GS.propRank(inst, p, nu[p]) <= GS.propRank(inst, p, rRun.matching[p]));
      }
      for (let r = 0; r < inst.n; r++) {
        assert.ok(GS.recvRank(inst, r, invR[r]) <= GS.recvRank(inst, r, invNu[r]));
        assert.ok(GS.recvRank(inst, r, invNu[r]) <= GS.recvRank(inst, r, invP[r]));
      }
    }
  }
});

// ============================================================================================
// 6. Lean 4 Web Snippets — URL encoding & completeness
// ============================================================================================

test("Snippets: all 5 labs have self-contained Lean 4 Web snippets with valid encoded URLs", () => {
  for (const lab of ["sql", "reductions", "sat", "streaming", "matching"]) {
    const code = Snip.SNIPPETS[lab];
    assert.equal(typeof code, "string");
    assert.ok(code.length > 200);
    assert.ok(!code.includes("sorry"), `Snippet ${lab} must not contain sorry`);
    assert.ok(!/^import\s/m.test(code), `Snippet ${lab} must be self-contained for live.lean-lang.org`);
    const url = Snip.leanWebUrl(code);
    assert.ok(url.startsWith("https://live.lean-lang.org/#code="));
    assert.equal(decodeURIComponent(url.slice("https://live.lean-lang.org/#code=".length)), code);
  }
});

// ============================================================================================
// 7. UI Controller Mount & Preset Rendering Smoke Check (DOM stub, zero external deps)
// ============================================================================================

test("UI mount: all 5 labs and all 29 presets render cleanly without errors or undefined leaks", () => {
  function makeStubContainer() {
    let html = "";
    return {
      get innerHTML() { return html; },
      set innerHTML(v) { html = String(v); },
      querySelectorAll() { return []; },
      querySelector() {
        return {
          value: "", selectionStart: 0, selectionEnd: 0,
          focus() {}, setSelectionRange() {},
        };
      },
    };
  }
  const esc = (s) => String(s).replace(/[&<>"']/g, (c) =>
    ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  const hashLog = [];
  const ctx = {
    meta: { sha: "7c6e4e4f6b", time: 0, repoUrl: "https://github.com/cslib-community/cslib-frontier", apiRoot: "../", guideRoot: "../guide/" },
    esc,
    apiLink: (mod, decl, label) => `<a href="../${mod}.html#${encodeURIComponent(decl)}">${esc(label)}</a>`,
    guideLink: (ch, label) => `<a href="../guide/${ch}">${esc(label)}</a>`,
    copyText() {},
    leanWebUrl: Snip.leanWebUrl,
    snippets: Snip.SNIPPETS,
    setPresetHash: (lab, preset) => hashLog.push([lab, preset]),
  };

  let totalPresets = 0;
  for (const [id, mod] of [
    ["sql", SQL], ["reductions", Red], ["sat", SAT], ["streaming", CM], ["matching", GS],
  ]) {
    const box = makeStubContainer();
    const ctrl = mod.mount(box, ctx);
    for (const preset of ctrl.presets) {
      totalPresets++;
      ctrl.selectPreset(preset.id);
      assert.ok(box.innerHTML.length > 500, `${id}/${preset.id} rendered unexpectedly small HTML`);
      assert.ok(!box.innerHTML.includes("undefined"), `${id}/${preset.id} leaked 'undefined' into HTML`);
      assert.ok(!box.innerHTML.includes("NaN"), `${id}/${preset.id} leaked 'NaN' into HTML`);
      assert.ok(box.innerHTML.includes("https://live.lean-lang.org/#code="),
        `${id}/${preset.id} missing Lean 4 Web link`);
      assert.ok(box.innerHTML.includes("../CslibFrontier/"),
        `${id}/${preset.id} missing CslibFrontier API link`);
    }
  }
  assert.ok(totalPresets >= 25);

  // Also check SQL buildLeanEvalSnippet on every SQL preset
  for (const p of SQL.PRESETS) {
    const q = SQL.parseSQL(SQL.DEFAULT_SCHEMA, p.sql);
    const lean = SQL.buildLeanEvalSnippet(SQL.DEFAULT_SCHEMA, p.db(), p.sql, q);
    assert.ok(lean.includes("import CslibFrontier.Languages.SQL.Simplify"));
    assert.ok(!lean.includes("sorry"));
  }
});

console.log(`All ${passed} playground engine test suites passed.`);
