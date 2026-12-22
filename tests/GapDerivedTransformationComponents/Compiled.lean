import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of induced transformations of derived functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedTransformationComponents/article.tex --lean tests/GapDerivedTransformationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedTransformationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedTransformationComponents "article.tex" "fnv1a64:cd5bba0539d7beae" with GapDerivedTransformationComponents.vocabulary
