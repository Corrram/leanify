import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The quotient of a universally effective relation coequalizes the two projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveRelationQuotient/article.tex --lean tests/GapEffectiveRelationQuotient/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveRelationQuotient.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveRelationQuotient "article.tex" "fnv1a64:b5094345f1bbb160" with GapEffectiveRelationQuotient.vocabulary
