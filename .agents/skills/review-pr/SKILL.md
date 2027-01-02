---
name: review-pr
description: Review one cslib-frontier pull request and record the decision as a gate.
---

# Review a pull request

1. Read the advisory scan, `python3 scripts/gates.py scan PR`, before judging.
2. Review the exact head under [policy/review.md](../../../policy/review.md#review-cycle).
3. Write the [review record](../../../policy/review.md#review-record) to a file and set the
   [gate](../../../policy/review.md#gates): `python3 scripts/gates.py stamp PR SHA review
   success|failure --reason "TEXT" --comment FILE`.
