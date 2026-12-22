import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring legs of diagrams of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapSetDiagramTestLegs/article.tex --lean tests/GapSetDiagramTestLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSetDiagramTestLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSetDiagramTestLegs "article.tex" "fnv1a64:2b6ba21f664c0e7b" with GapSetDiagramTestLegs.vocabulary
