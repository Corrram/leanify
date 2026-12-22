import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the right unit isomorphism for an enriched functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedRightUnitValues/article.tex --lean tests/GapEnrichedRightUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedRightUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedRightUnitValues "article.tex" "fnv1a64:217a1e9c3baa1fb5" with GapEnrichedRightUnitValues.vocabulary
