import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two endpoint restrictions of a finite diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrdinalDiagramRestrictions/article.tex --lean tests/GapOrdinalDiagramRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrdinalDiagramRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrdinalDiagramRestrictions "article.tex" "fnv1a64:bfb3d37e5a0fa900" with GapOrdinalDiagramRestrictions.vocabulary
