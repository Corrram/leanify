import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The essential image of a reconstructed heart embedding is the heart of the given t-structure.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeartEssentialImage/article.tex --lean tests/GapHeartEssentialImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeartEssentialImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeartEssentialImage "article.tex" "fnv1a64:6e44c4149db5bd38" with GapHeartEssentialImage.vocabulary
