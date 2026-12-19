import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Diagrams on sums and joins.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumDiagramRestrictions/article.tex --lean tests/GapSumDiagramRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumDiagramRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumDiagramRestrictions "article.tex" "fnv1a64:11659ec868396562" with GapSumDiagramRestrictions.vocabulary
