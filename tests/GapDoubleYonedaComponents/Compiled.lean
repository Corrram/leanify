import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The restricted Yoneda comparison on representables.
Regenerate the pin with

    lake exe leanify prepare tests/GapDoubleYonedaComponents/article.tex --lean tests/GapDoubleYonedaComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDoubleYonedaComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDoubleYonedaComponents "article.tex" "fnv1a64:654a86f986611928" with GapDoubleYonedaComponents.vocabulary
