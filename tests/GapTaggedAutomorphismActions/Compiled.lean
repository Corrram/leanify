import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing notation on automorphism groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapTaggedAutomorphismActions/article.tex --lean tests/GapTaggedAutomorphismActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTaggedAutomorphismActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTaggedAutomorphismActions "article.tex" "fnv1a64:7b604d9e22c233a6" with GapTaggedAutomorphismActions.vocabulary
