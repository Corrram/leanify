import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A composite in the refinement of a presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveCompositeArrow/article.tex --lean tests/GapPresieveCompositeArrow/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveCompositeArrow.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveCompositeArrow "article.tex" "fnv1a64:480bc40912a7c262" with GapPresieveCompositeArrow.vocabulary
