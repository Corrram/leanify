import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Degreewise splittings under extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtendedComplexSplittings/article.tex --lean tests/GapExtendedComplexSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtendedComplexSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtendedComplexSplittings "article.tex" "fnv1a64:22c43e48db88e325" with GapExtendedComplexSplittings.vocabulary
