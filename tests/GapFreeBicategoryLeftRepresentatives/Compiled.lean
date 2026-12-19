import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal arrows for the left unitor in a free bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryLeftRepresentatives/article.tex --lean tests/GapFreeBicategoryLeftRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryLeftRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryLeftRepresentatives "article.tex" "fnv1a64:bc61de9eaaed4cf6" with GapFreeBicategoryLeftRepresentatives.vocabulary
