import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transformation components over a discrete category.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteTransformationAssemblyValues/article.tex --lean tests/GapDiscreteTransformationAssemblyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteTransformationAssemblyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteTransformationAssemblyValues "article.tex" "fnv1a64:f0b6285678a183ca" with GapDiscreteTransformationAssemblyValues.vocabulary
