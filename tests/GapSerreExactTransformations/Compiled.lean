import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Exact functors and Serre localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapSerreExactTransformations/article.tex --lean tests/GapSerreExactTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSerreExactTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSerreExactTransformations "article.tex" "fnv1a64:03e1f812483bfc86" with GapSerreExactTransformations.vocabulary
