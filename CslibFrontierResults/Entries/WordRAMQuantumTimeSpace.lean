/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.WordRAM.NondetTuring
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.ArithmeticNepomnjascii.CRT
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation

/-!
# Collected results: word-RAM quasilinear `NTIME`, CRT sign recovery, and quantum time–space
-/

register_result "wordram-additive-quasilinear-ntime" where
  title := "Quasilinear nondeterministic multi-tape Turing simulation of additive word-RAM time"
  topic := "time complexity"
  sources := [
    { paper := GurevichShelah1989, theorem := unverified, locator := unverified },
    { paper := CookReckhow1973, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.WordRAM.mem_NTIME_inter_coNTIME_of_mem_RAMTIME_additive]
  corollaries := [
    Cslib.WordRAM.verifyAdditiveExec_sound,
    Cslib.WordRAM.verifyAdditiveExec_complete,
    Cslib.WordRAM.computableInO_verifyAdditiveExec
  ]
  review := .recorded
  scope := "Fixed deterministic word-RAM programs over Basis.additive (RAMTIME .additive enc T) \
    for arbitrary injective encodings enc : alpha -> List Bool and time-constructible T : Nat -> \
    Nat. Proves membership in both NTIME and coNTIME on bare multi-tape Turing machines at time \
    (n + T n + 1) * (Nat.size (n + T n + 1) + 1) ^ d for a constant d via chronological-trace \
    verification and LSB radix sort on (addr, time), giving an unconditional quasilinear \
    verifier bound on all certificates (valid or malformed). Restricted to Basis.additive rather \
    than multiplication or arbitrary word-RAM instruction sets."

register_result "crt-doubling-sign-recovery" where
  title := "Fair-coin word-RAM path counts and CRT dyadic doubling sign recovery"
  topic := "randomized complexity"
  sources := [
    { paper := AllenderBuhrmanKouckyVanMelkebeekRonneburger2006,
      theorem := unverified, locator := unverified },
    { paper := Gill1977, theorem := unverified, locator := unverified },
    { paper := vanMelkebeekWatson2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.crt_doubling_sign_recovery_iff,
    Cslib.Complexity.crt_circle_identity
  ]
  corollaries := [
    Cslib.WordRAM.half_lt_randAcceptProb_iff_fairPathCount,
    Cslib.Complexity.crt_doubling_first_unique
  ]
  review := .recorded
  scope := "Elementary Chinese Remainder Theorem circle identity and dyadic doubling sign \
    recovery for any Y >= 1 and integer X with 8 * |X| < oddPrimorial Y, using odd primes up to \
    Y and B = crtPrecBits Y dyadic precision bits, together with the exact fair-coin \
    word-RAM path-count identity 2 ^ T * randAcceptProb = sum fairPathCount for FairPrTISP_RAM \
    programs whose Instr.rand draws fair coins (regs src = 1). Covers the number-theoretic and \
    fair-coin path-count engine rather than a full TC0/logspace division circuit construction."

register_result "vmw-bqtisp-subset-prtisp-ram" where
  title := "Time-space efficient unbounded-error randomized simulation of quantum word RAMs"
  topic := "quantum complexity"
  sources := [
    { paper := vanMelkebeekWatson2012, theorem := unverified, locator := unverified },
    { paper := FortnowRogers1999, theorem := unverified, locator := unverified },
    { paper := Watrous2003, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.BQTISP_RAM_subset_FairPrTISP_RAM,
    Cslib.Complexity.BQTISP_RAM_subset_PrTISP_RAM
  ]
  corollaries := [
    Cslib.Quantum.vmwAcceptProb_eq,
    Cslib.Quantum.half_lt_vmwAcceptProb_iff
  ]
  review := .recorded
  scope := "Word-RAM real-basis specialization of the van Melkebeek-Watson simulation: proves \
    BQTISP_RAM .standard enc t s subset FairPrTISP_RAM .standard enc t s subset PrTISP_RAM \
    .standard enc t s for arbitrary t, s : Nat -> Nat and injective enc : alpha -> List Bool. \
    The quantum model uses a measurement-oblivious deterministic word-RAM controller emitting \
    operations over the real universal gate set {H, NOT, CNOT, Toffoli} with mid-circuit \
    computational-basis measurements, qubit resets to |0>, and local classical control, charging \
    classical write-footprint words plus active qubits (W.card + q) to space; the simulation \
    incurs constant-factor word-RAM time and space overhead and zero ancilla blowup. Does not \
    cover general complex-amplitude gates or multi-tape quantum Turing machines."
