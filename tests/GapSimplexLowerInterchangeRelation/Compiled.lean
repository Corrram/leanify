import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The lower interchange identity for a functor from the presented simplex category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplexLowerInterchangeRelation/article.tex --lean tests/GapSimplexLowerInterchangeRelation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplexLowerInterchangeRelation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplexLowerInterchangeRelation "article.tex" "fnv1a64:2e51b034aec5dda7" with GapSimplexLowerInterchangeRelation.vocabulary
