import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A transition in a locally directed open cover commutes with the maps to the base.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectedCoverTransition/article.tex --lean tests/GapDirectedCoverTransition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectedCoverTransition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectedCoverTransition "article.tex" "fnv1a64:dafebe2af181bb56" with GapDirectedCoverTransition.vocabulary
