import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in every prescribed preimage.
Regenerate the pin with

    lake exe leanify prepare tests/GapPreimageDiagramRange/article.tex --lean tests/GapPreimageDiagramRange/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPreimageDiagramRange.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPreimageDiagramRange "article.tex" "fnv1a64:115b30b4b2cc6e66" with GapPreimageDiagramRange.vocabulary
