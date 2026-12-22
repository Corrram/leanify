import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of a morphism of descent data on a chosen chart.
Regenerate the pin with

    lake exe leanify prepare tests/GapDescentMorphismValue/article.tex --lean tests/GapDescentMorphismValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDescentMorphismValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDescentMorphismValue "article.tex" "fnv1a64:03fb487e780d3490" with GapDescentMorphismValue.vocabulary
