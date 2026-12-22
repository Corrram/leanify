import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bijections of disjoint unions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDisjointReassociations/article.tex --lean tests/GapDisjointReassociations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDisjointReassociations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDisjointReassociations "article.tex" "fnv1a64:b458e8258967d15a" with GapDisjointReassociations.vocabulary
