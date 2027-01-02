/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.TQBF.PrefixScan

/-!
# Collected results: true quantified Boolean formulas in linear alternating time

Records the native sequential-tape theorem from cslib-community/cslib-frontier#25874.
Immerman (1999, Proposition 2.31) uses random-access input; this entry does not
claim a transfer to the book's input model or representation.

Catalogue entry suggested by chris-ai1 in the review of cslib-community/cslib-frontier#25874.
-/

register_result "tqbf-linear-alternating-time" where
  title := "True quantified Boolean formulas in linear alternating time"
  topic := "time complexity"
  original := true
  sources := []
  theorems := [Cslib.Complexity.image_TQBF_mem_ATIME]
  scope := "On every raw bit string w, a sequential alternating multitape Turing machine halts \
    on each branch within 19 * w.length + 25 steps. It accepts exactly the encQBF encodings \
    of true closed quantified Boolean formulas and rejects malformed words. The result does \
    not establish a transfer to Immerman's random-access input model or representation."
