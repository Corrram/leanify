import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The full subcategory inclusion at a pseudofunctor object.
Regenerate the pin with

    lake exe leanify prepare tests/GapPseudoObjectPropertyInclusionValues/article.tex --lean tests/GapPseudoObjectPropertyInclusionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPseudoObjectPropertyInclusionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPseudoObjectPropertyInclusionValues "article.tex" "fnv1a64:16f97ea671d5115e" with GapPseudoObjectPropertyInclusionValues.vocabulary
