import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images under group homomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedGroupImages/article.tex --lean tests/GapMarkedGroupImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedGroupImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedGroupImages "article.tex" "fnv1a64:d13100eb01911b2f" with GapMarkedGroupImages.vocabulary
