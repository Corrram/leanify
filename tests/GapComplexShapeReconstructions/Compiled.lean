import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Embeddings of complex shapes.
Regenerate the pin with

    lake exe leanify prepare tests/GapComplexShapeReconstructions/article.tex --lean tests/GapComplexShapeReconstructions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComplexShapeReconstructions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComplexShapeReconstructions "article.tex" "fnv1a64:ed6333dfabf65210" with GapComplexShapeReconstructions.vocabulary
