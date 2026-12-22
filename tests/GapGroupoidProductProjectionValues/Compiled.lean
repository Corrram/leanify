import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a product of groupoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupoidProductProjectionValues/article.tex --lean tests/GapGroupoidProductProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupoidProductProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupoidProductProjectionValues "article.tex" "fnv1a64:527c508d3f8007c3" with GapGroupoidProductProjectionValues.vocabulary
