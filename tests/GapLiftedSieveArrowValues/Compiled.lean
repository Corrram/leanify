import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a universe lifted sieve inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedSieveArrowValues/article.tex --lean tests/GapLiftedSieveArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedSieveArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedSieveArrowValues "article.tex" "fnv1a64:ed2ec232142c7535" with GapLiftedSieveArrowValues.vocabulary
