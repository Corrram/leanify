import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components after deleting finite vertex sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplementComponents/article.tex --lean tests/GapComplementComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplementComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplementComponents "article.tex" "fnv1a64:25c06ac13fa5f4bf" with GapComplementComponents.vocabulary
