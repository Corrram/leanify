import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Erasing and replacing a marked coefficient.
Regenerate the pin with

    lake exe leanify prepare tests/GapSeriesCoefficientEditing/article.tex --lean tests/GapSeriesCoefficientEditing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSeriesCoefficientEditing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSeriesCoefficientEditing "article.tex" "fnv1a64:3f43bf277c634a86" with GapSeriesCoefficientEditing.vocabulary
