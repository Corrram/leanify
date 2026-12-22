import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity constraints of a lax functor to a locally groupoidal bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxLocallyGroupoidValues/article.tex --lean tests/GapLaxLocallyGroupoidValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxLocallyGroupoidValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxLocallyGroupoidValues "article.tex" "fnv1a64:00a1f335f49d59d4" with GapLaxLocallyGroupoidValues.vocabulary
