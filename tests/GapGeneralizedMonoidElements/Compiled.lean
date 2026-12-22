import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generalized elements of internal monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneralizedMonoidElements/article.tex --lean tests/GapGeneralizedMonoidElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneralizedMonoidElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneralizedMonoidElements "article.tex" "fnv1a64:dbe3a89eba0a9ef0" with GapGeneralizedMonoidElements.vocabulary
