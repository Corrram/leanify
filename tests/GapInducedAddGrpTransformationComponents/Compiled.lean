import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of an induced transformation on additive group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedAddGrpTransformationComponents/article.tex --lean tests/GapInducedAddGrpTransformationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedAddGrpTransformationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedAddGrpTransformationComponents "article.tex" "fnv1a64:2a53cfc6e50efe03" with GapInducedAddGrpTransformationComponents.vocabulary
