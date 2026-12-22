import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components between adjacent faces.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdjacentFaceComponents/article.tex --lean tests/GapAdjacentFaceComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdjacentFaceComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdjacentFaceComponents "article.tex" "fnv1a64:9fe278b5ec8b1988" with GapAdjacentFaceComponents.vocabulary
