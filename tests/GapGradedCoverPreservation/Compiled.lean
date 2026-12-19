import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The grade of a covering pair is a covering pair.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedCoverPreservation/article.tex --lean tests/GapGradedCoverPreservation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedCoverPreservation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedCoverPreservation "article.tex" "fnv1a64:775bf46abbe6391a" with GapGradedCoverPreservation.vocabulary
