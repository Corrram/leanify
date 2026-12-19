import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Morphisms of representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationHomModels/article.tex --lean tests/GapRepresentationHomModels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationHomModels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationHomModels "article.tex" "fnv1a64:754492b4da00bf29" with GapRepresentationHomModels.vocabulary
