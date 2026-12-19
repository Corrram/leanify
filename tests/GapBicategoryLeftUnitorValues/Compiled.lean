import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left unitor in the category of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBicategoryLeftUnitorValues/article.tex --lean tests/GapBicategoryLeftUnitorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBicategoryLeftUnitorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBicategoryLeftUnitorValues "article.tex" "fnv1a64:41f9c2f91daca9f3" with GapBicategoryLeftUnitorValues.vocabulary
