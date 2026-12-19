import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit triangle for sheafification through a model.
Regenerate the pin with

    lake exe leanify prepare tests/GapModelSheafificationTriangleValues/article.tex --lean tests/GapModelSheafificationTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModelSheafificationTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModelSheafificationTriangleValues "article.tex" "fnv1a64:121ffa1223c86e9a" with GapModelSheafificationTriangleValues.vocabulary
