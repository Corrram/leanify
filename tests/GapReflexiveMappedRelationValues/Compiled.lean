import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of a reflexive relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveMappedRelationValues/article.tex --lean tests/GapReflexiveMappedRelationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveMappedRelationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveMappedRelationValues "article.tex" "fnv1a64:d5f18b7e0bd0b116" with GapReflexiveMappedRelationValues.vocabulary
