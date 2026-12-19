import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projection of a classified subobject.
Regenerate the pin with

    lake exe leanify prepare tests/GapClassifierProjectionValues/article.tex --lean tests/GapClassifierProjectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClassifierProjectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClassifierProjectionValues "article.tex" "fnv1a64:7d99b06cafde7832" with GapClassifierProjectionValues.vocabulary
