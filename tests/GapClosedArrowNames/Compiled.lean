import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naming a morphism by a global element.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedArrowNames/article.tex --lean tests/GapClosedArrowNames/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedArrowNames.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedArrowNames "article.tex" "fnv1a64:962ab81cb65ceed4" with GapClosedArrowNames.vocabulary
