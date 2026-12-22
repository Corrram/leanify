import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The chosen component of a graded enriched natural transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTransformationComponent/article.tex --lean tests/GapGradedTransformationComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTransformationComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTransformationComponent "article.tex" "fnv1a64:c5952b295198e146" with GapGradedTransformationComponent.vocabulary
