import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Simultaneously equalizing three arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredTripleEqualizations/article.tex --lean tests/GapFilteredTripleEqualizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredTripleEqualizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredTripleEqualizations "article.tex" "fnv1a64:80f0d434b2e489de" with GapFilteredTripleEqualizations.vocabulary
