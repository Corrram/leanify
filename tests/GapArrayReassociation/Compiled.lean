import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reassociation of array dimensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapArrayReassociation/article.tex --lean tests/GapArrayReassociation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapArrayReassociation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapArrayReassociation "article.tex" "fnv1a64:1c31ed88588a6724" with GapArrayReassociation.vocabulary
