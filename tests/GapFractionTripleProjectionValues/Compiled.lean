import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shared components of pairs of fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionTripleProjectionValues/article.tex --lean tests/GapFractionTripleProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionTripleProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionTripleProjectionValues "article.tex" "fnv1a64:d4bf4a2f9e1406d7" with GapFractionTripleProjectionValues.vocabulary
