import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transformations of oplax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapOplaxTransformations/article.tex --lean tests/GapOplaxTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOplaxTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOplaxTransformations "article.tex" "fnv1a64:58a8786a8c962804" with GapOplaxTransformations.vocabulary
