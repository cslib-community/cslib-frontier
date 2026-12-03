/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Languages.Electrical.DeltaSigma

/-!
# Delta-sigma modulators for fractional-N synthesis
-/

register_result "mash-noise-transfer" where
  title := "Noise transfer of the MASH 1-1-…-1 modulator"
  topic := "circuit theory"
  sources := [
    { paper := Banerjee2017, theorem := "Eq. 10.4", locator := "Ch. 10, p. 75" },
    { paper := MillerConley1991, theorem := "Eq. 6",
      locator := "Fig. 8 and Eqs. 4–6, p. 580; Fig. 10, p. 581" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.noise_transfer
  ]
  review := .recorded
  reviewNote := "The non-author review reviewer-neon-6a8b-pr10568-d checked the statement and \
    hypotheses at b838ce0904 and checked Banerjee's Eq. 10.4 (p. 75) in the TI PDF. Miller and \
    Conley's Eq. 6 (p. 580; Figs. 8 and 10) was checked in the PDF by the author and by a \
    separate-context agent that did not write this code, as reported in the author's reply on \
    #10568. https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7366413124"
  scope := "The MASH 1-1-…-1 modulator of order k + 1 with modulus M, started from the reset \
    state (every accumulator and register zero), driven by any natural-number input sequence x. \
    The accumulators count up with no clock delays, and the output is formed by the cascade of \
    differentiators. With y the output and e n the residue of the last accumulator after cycle \
    n, M Y = X − (1 − X)^(k+1) E holds as an identity of formal power series over ℤ, that is, \
    of integer sequences with zero history; the sources state it as a z-domain relation with \
    quantization error −e / M, Banerjee for every order and Miller and Conley for three \
    stages. That error lies in (−1, 0] by \
    Cslib.Electrical.DeltaSigma.MASH.lastAcc_runState_reset_lt. Banerjee's sign convention for \
    the output range (Table 10.2, p. 74) is the mirror image of this one."

register_result "mash-period" where
  title := "Period of the MASH 1-1-…-1 modulator for a constant input"
  topic := "circuit theory"
  sources := [
    { paper := Banerjee2017, theorem := "Table 21.7 and Eqs. 21.6–21.14",
      locator := "Ch. 21, pp. 179–181" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.minimalPeriod_reset,
    Cslib.Electrical.DeltaSigma.MASH.period_eq
  ]
  review := .recorded
  reviewNote := "The author checked the locators against the TI PDF. The non-author review \
    reviewer-neon-6a8b-pr10568-d checked the statements and hypotheses at b838ce0904 against \
    Table 21.7 and Eqs. 21.6–21.14 in the TI PDF. \
    https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7366413124"
  scope := "For every order k ≥ 1, modulus M > 0 and constant input F, the reset state of the \
    MASH 1-1-…-1 modulator has minimal period M' · gcd(lcm(1, …, k), M'^k) under the \
    next-state map, with M' = M / gcd(F, M); this is the period of the whole state, \
    accumulators and registers. The source tabulates orders 1 to 4 for a fraction in lowest \
    terms (period_eq spells those out); the theorem covers every order and every F. The output \
    has the same period (output_add_period) but its minimal period may be smaller and is not \
    determined here."

register_result "mash-third-order-odd-seed" where
  title := "An odd first-stage seed gives the MASH 1-1-1 its maximal sequence length"
  topic := "circuit theory"
  sources := [
    { paper := HosseiniKennedy2007, theorem := "Table I, order-3 row",
      locator := "Table I and the text below it, p. 2629" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.map_acc_runState_eq_iff_of_odd
  ]
  review := .recorded
  reviewNote := "The non-author review reviewer-neon-6a8b-pr10568-d checked the statement and \
    hypotheses at b838ce0904 but could not open the PDF. Table I and pp. 2629–2631 and \
    Appendices I–II were checked in the PDF (from the rendered pages) by the author and by a \
    separate-context agent that did not write this code, as reported in the author's reply on \
    #10568. https://github.com/cslib-community/cslib-frontier/pull/10568#issuecomment-7366413124"
  scope := "For the third-order MASH 1-1-1 with modulus 2^n, any constant input, any registers \
    and any accumulator seeds below 2^n with the first one odd, the accumulators are back at \
    their seeds exactly at the multiples of 2^(n+1): the exact return period of the \
    accumulators is 2^(n+1), the maximal period MASH.period 3 (2^n). The table's minimum and \
    maximum sequence lengths, both 2^(n₀+1), are read as this return period, the \
    notion of the paper's own period proofs (Appendices I–II, for its modified structure), \
    which require e[n] = e[n + N] of the accumulator residues (Eq. 45, p. 2636). From cycle 3 on \
    the minimal period of the whole state divides 2^(n+1) (minimalPeriod_runState_dvd); the \
    minimal period of the output is not proved separately. The source proves orders 1 to 3 in \
    its reference [13]; the rows for orders 2, 4 and 5 are the entry \
    mash-odd-seed-other-orders."

register_result "mash-odd-seed-other-orders" where
  title := "Sequence lengths of the MASH 1-1-…-1 with an odd first-stage seed at orders 2, 4 and 5"
  topic := "circuit theory"
  sources := [
    { paper := HosseiniKennedy2007, theorem := "Table I, order-2, order-4 and order-5 rows",
      locator := "Table I and the text below it, p. 2629; p. 2631" }
  ]
  theorems := [
    Cslib.Electrical.DeltaSigma.MASH.two_pow_dvd_of_map_acc_runState_order_two,
    Cslib.Electrical.DeltaSigma.MASH.map_acc_runState_eq_iff_order_two_two,
    Cslib.Electrical.DeltaSigma.MASH.map_acc_runState_eq_iff_order_two_odd,
    Cslib.Electrical.DeltaSigma.MASH.two_pow_succ_dvd_of_odd,
    Cslib.Electrical.DeltaSigma.MASH.map_acc_runState_eq_iff_of_odd_five
  ]
  review := .recorded
  reviewNote := "The non-author review reviewer-neon-6a8b-pr10576-d checked the statements and \
    hypotheses at 165273ec97 against the machine but could not open the PDF. Table I and \
    pp. 2629–2631 were checked in the PDF (from the rendered pages) by the author and by a \
    separate-context agent that did not write this code, which also brute-forced the rows for \
    small n, as reported in the author's reply on #10576. \
    https://github.com/cslib-community/cslib-frontier/pull/10576#issuecomment-7367060611"
  scope := "The MASH 1-1-…-1 with modulus 2^n, a constant input, any registers and accumulator \
    seeds below 2^n with the first one odd; as for the order-3 entry, the table's sequence \
    lengths are read as the return period of the accumulators. Order 2: every return is at a \
    multiple of 2^(n-1), and the returns are exactly the multiples of 2^(n+1) for an odd input \
    (n ≥ 1) and exactly the multiples of 2^(n-1) for input 2 and seeds (1, 0) (n ≥ 2), so both \
    ends of the row are attained; for n = 1 the table's minimum 2^0 = 1 is not attained. Orders \
    3 and more: every return is at a multiple of 2^(n+1); at order 4 the accumulators also \
    return after 2^(n+2) cycles (map_acc_runState_period), so the period lies between the two \
    ends of the row, but that both ends are attained is only checked by the kernel at n = 3 \
    (tests), not proved for every n. Order 5: the returns are exactly the multiples of \
    2^(n+2), the row's value. The source reports rows 4 and 5 as empirical results of its \
    reference [12] and proves only orders 1 to 3 (p. 2631); here they are proved from the \
    machine."
