import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction on enriched hom objects by identity comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedHomRestrictionValues/article.tex --lean tests/GapEnrichedHomRestrictionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedHomRestrictionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedHomRestrictionValues "article.tex" "fnv1a64:b2b5b3f5bb175f20" with GapEnrichedHomRestrictionValues.vocabulary
