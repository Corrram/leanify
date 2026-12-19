import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying inverse of an enriched natural isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedInverseTransformationValues/article.tex --lean tests/GapEnrichedInverseTransformationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedInverseTransformationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedInverseTransformationValues "article.tex" "fnv1a64:4b92c5e4a1b1392b" with GapEnrichedInverseTransformationValues.vocabulary
