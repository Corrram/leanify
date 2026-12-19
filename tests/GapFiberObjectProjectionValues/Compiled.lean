import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a chosen fiber representative.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberObjectProjectionValues/article.tex --lean tests/GapFiberObjectProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberObjectProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberObjectProjectionValues "article.tex" "fnv1a64:e1ad02dd64cfd5fc" with GapFiberObjectProjectionValues.vocabulary
