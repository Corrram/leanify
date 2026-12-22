import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The double plus construction as a sheafification functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoublePlusSheafificationValues/article.tex --lean tests/GapDoublePlusSheafificationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoublePlusSheafificationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoublePlusSheafificationValues "article.tex" "fnv1a64:f94fc9f1f222c909" with GapDoublePlusSheafificationValues.vocabulary
