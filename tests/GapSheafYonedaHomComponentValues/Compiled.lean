import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation at the identity in the sheaf Yoneda comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafYonedaHomComponentValues/article.tex --lean tests/GapSheafYonedaHomComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafYonedaHomComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafYonedaHomComponentValues "article.tex" "fnv1a64:4f48dfe6b6673026" with GapSheafYonedaHomComponentValues.vocabulary
