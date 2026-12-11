# Brief: sorts built from types (wave 3 of full Mathlib support)

Read /tmp/probe/CORE_BRIEF.md (all addenda), /tmp/probe/AGENT_BRIEF.md and /tmp/probe/DEVICE_BRIEF.md first; their rules
hold (own working copy, `flock /tmp/leanify-build.lock` with a timeout around every lake/lean run, generator from
LEANIFY_ROOT, nonvocab.patch for everything not generated, proofs copied, REPORT.md kept current, no writes to
/home/claude/leanify, regression line "472 of 472 readings unchanged"). 2 cores and 7 GB shared with other agents.

## The rows
/tmp/probe/sorts_rows.tsv (2939 blocked Mathlib declarations, 869 with 10 or more uses; columns name, uses, needs, shape,
sig, doc, module; by uses). Each needs, besides what the core reads or says through a device, a type BUILT FROM TYPES that
the core does not bind yet: TensorProduct 338, List 242, Finsupp 205, Sum 204, Sigma 165, MvPolynomial 160, ENNReal 140,
Option 125, Multiset 123, Bool 111, PowerSeries 83, DirectSum 82, (Add)MonoidAlgebra 149, DFinsupp 76, WithTop/WithBot
114, ENat 62, MvPowerSeries 56, Sym2 54, List.Vector 49, Cardinal 48, PiTensorProduct 44, Ordinal 43, HahnSeries 41, …

## What exists
A sort built from a type is already a class of the field `types` (Leanify/Library/Types.lean): `polynomial`
(`{ name := w!"polynomial", lean := w!"Polynomial", needs := [10] }`, its constants typed with `POL`), `square matrix`
(`pairs := true`, `args := [.par 1]`: built from two types of the article), measures, morphisms of a category (an
indexed sort). Read how a sentence binds `Let $p$ be a polynomial over $R$` and an `$n\times n$` matrix, and how
scripts/mathlib_gap.py decides that a head is readable (READABLE; `Polynomial` is in it).

## The work
1. For each family, in order of rows unblocked, decide how an article says an object of it and add the sort the same
   way as `polynomial`: `a list of elements of $X$`, `a multiset of elements of $X$`, `a finitely supported function
   from $X$ to $M$` (`X →₀ M`), `a polynomial in the variables $\sigma$ over $R$` / `a formal power series over $R$`,
   `an element of the tensor product $M\otimes_R N$`, `an element of $X\sqcup Y$` (`Sum`), `an element of the direct sum`,
   the group algebra, `an extended nonnegative real number` (ℝ≥0∞) and the other extended types, `a cardinal`,
   `an ordinal`, … Keep to what articles write; where a family needs a reader change, make it conservative (472 of 472
   readings unchanged) and say so in REPORT.md; if it needs a redesign of `Ty`, write the design and its cost and move on.
2. Add the readable heads to scripts/mathlib_gap.py (READABLE), regenerate the ledger in your copy
   (`lake exe glossary --models > tests/ModelsCheck/Check.lean`, `lake exe mathlibgap leanify tests/ModelsCheck/Check.lean
   .mathlib-gap/leanify.jsonl`, `python3 scripts/mathlib_gap.py --reuse`) and report the open/blocked counts.
3. Mass-produce the unblocked rows (templates, batched `#check @Name` signatures, test articles GapSort<letter>N of 20
   claims or fewer, certified claims), most-used first; skip Lean plumbing with a one-line reason.
4. Checkpoints in /tmp/agent-<letter>/ckpt-N/ after each family that works (nonvocab.patch, gen.py + lib.py, articles.py,
   proofs/, done list, regression lines), so the main session integrates while you go on.
