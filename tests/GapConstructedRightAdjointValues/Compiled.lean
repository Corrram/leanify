import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The counit of the right adjoint determined by a family of hom set equivalences.
Regenerate the pin with

    lake exe leanify prepare tests/GapConstructedRightAdjointValues/article.tex --lean tests/GapConstructedRightAdjointValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConstructedRightAdjointValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConstructedRightAdjointValues "article.tex" "fnv1a64:b1be6dfd49b8c38c" with GapConstructedRightAdjointValues.vocabulary
