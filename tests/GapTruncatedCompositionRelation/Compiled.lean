import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A filled triangle identifies the composite path with the third edge in the homotopy category.
Regenerate the pin with

    lake exe leanify prepare tests/GapTruncatedCompositionRelation/article.tex --lean tests/GapTruncatedCompositionRelation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTruncatedCompositionRelation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTruncatedCompositionRelation "article.tex" "fnv1a64:82ce9e0306f7842b" with GapTruncatedCompositionRelation.vocabulary
