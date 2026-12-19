import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The costructured arrow of a colimit presentation.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassColimitCostructuredComponents/article.tex --lean tests/GapClassColimitCostructuredComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassColimitCostructuredComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassColimitCostructuredComponents "article.tex" "fnv1a64:fb2d8688c276781f" with GapClassColimitCostructuredComponents.vocabulary
