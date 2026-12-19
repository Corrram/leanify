import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for a colimit presentation by objects satisfying a given property.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitPresentationComparison/article.tex --lean tests/GapColimitPresentationComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitPresentationComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitPresentationComparison "article.tex" "fnv1a64:38bb454fbeeccff2" with GapColimitPresentationComparison.vocabulary
