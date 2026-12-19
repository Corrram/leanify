import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The ideal of a relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelationIdealQuotients/article.tex --lean tests/GapRelationIdealQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelationIdealQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelationIdealQuotients "article.tex" "fnv1a64:30e2423486747b0e" with GapRelationIdealQuotients.vocabulary
