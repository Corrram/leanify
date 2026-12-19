import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The objects of a union of bounded diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapBoundedDiagramUnions/article.tex --lean tests/GapBoundedDiagramUnions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBoundedDiagramUnions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBoundedDiagramUnions "article.tex" "fnv1a64:f22a351b1eca4f56" with GapBoundedDiagramUnions.vocabulary
