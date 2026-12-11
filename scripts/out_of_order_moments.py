#!/usr/bin/env python3
"""Exact reference recognizer for fixed alternating-block languages.

This accompanies CslibFrontier.Computability.Streaming.OutOfOrderMoments.
The caller promises a permutation of the n indexed input bits. The recognizer
does not retain a set of already-seen positions, which would spoil its space
bound. The decoder enumerates boundaries and is not a fast practical parser.

Run `python scripts/out_of_order_moments.py --check` for an independent check
against run counting, including a moment collision between two nonmembers.
"""

from __future__ import annotations

import argparse
from math import comb
from random import Random
from typing import Iterable


def power_sums(end: int, degree: int) -> list[int]:
    """Return sums of i**j for 0 <= i < end and 0 <= j <= degree."""
    sums: list[int] = []
    for j in range(degree + 1):
        numerator = end ** (j + 1) - sum(
            comb(j + 1, r) * sums[r] for r in range(j)
        )
        quotient, remainder = divmod(numerator, j + 1)
        assert remainder == 0
        sums.append(quotient)
    return sums


def candidate_moments(n: int, cuts: tuple[int, ...]) -> tuple[int, ...]:
    """Moments of the word toggling from a to b at each sorted cutoff."""
    degree = len(cuts)
    moments = [0] * (degree + 1)
    boundaries = (0, *cuts, n)
    for block in range(1, degree + 1, 2):
        left = power_sums(boundaries[block], degree)
        right = power_sums(boundaries[block + 1], degree)
        for j in range(degree + 1):
            moments[j] += right[j] - left[j]
    return tuple(moments)


def cutoff_vectors(n: int, count: int) -> Iterable[tuple[int, ...]]:
    """Enumerate sorted cutoffs using count integer registers and no input pool."""
    cuts = [0] * count
    while True:
        yield tuple(cuts)
        index = count - 1
        while index >= 0 and cuts[index] == n:
            index -= 1
        if index < 0:
            return
        successor = cuts[index] + 1
        for tail in range(index, count):
            cuts[tail] = successor


def recognize(n: int, cutoffs: int, stream: Iterable[tuple[int, bool]]) -> bool:
    """Recognize a* b* ... with cutoffs+1 blocks; exactly-once input promised."""
    if n < 0 or cutoffs < 0:
        raise ValueError("length and cutoff count must be nonnegative")
    moduli = [(n + 1) ** (j + 1) for j in range(cutoffs + 1)]
    moments = [0] * (cutoffs + 1)
    for position, bit in stream:
        if not 0 <= position < n:
            raise ValueError("position outside the word")
        if bit:
            power = 1
            for j, modulus in enumerate(moduli):
                moments[j] = (moments[j] + power) % modulus
                power *= position
    target = tuple(moments)
    return any(
        candidate_moments(n, cuts) == target
        for cuts in cutoff_vectors(n, cutoffs)
    )


def direct_member(word: tuple[bool, ...], cutoffs: int) -> bool:
    """Independent specification, counting changes from an implicit initial a."""
    previous = False
    changes = 0
    for bit in word:
        changes += bit != previous
        previous = bit
    return changes <= cutoffs


def check() -> None:
    """Exercise the decoder, order independence, and candidate-only uniqueness."""
    rng = Random(6392924859485170345)
    count = 0
    for n in range(8):
        for mask in range(1 << n):
            word = tuple(bool(mask & (1 << i)) for i in range(n))
            items = list(enumerate(word))
            rng.shuffle(items)
            for d in (0, 1, 3, 5):
                assert recognize(n, d, iter(items)) == direct_member(word, d), (n, mask, d)
                count += 1
    assert recognize(6, 5, enumerate((False, True) * 3))
    assert not recognize(6, 5, enumerate((True, False) * 3))
    # Thue-Morse/Prouhet: the six moments do not determine every arbitrary word.
    left = tuple(i.bit_count() % 2 == 0 for i in range(64))
    right = tuple(not bit for bit in left)
    signature = lambda w: tuple(sum(i**j for i, bit in enumerate(w) if bit) for j in range(6))
    assert left != right and signature(left) == signature(right)
    assert not direct_member(left, 5) and not direct_member(right, 5)
    print(f"Passed {count} decoder/specification comparisons, boundary cases, and nonmember collision.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        parser.print_help()
