import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal arrows for the right unitor in a free bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryRightRepresentatives/article.tex --lean tests/GapFreeBicategoryRightRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryRightRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryRightRepresentatives "article.tex" "fnv1a64:f435b37df2e2f4c5" with GapFreeBicategoryRightRepresentatives.vocabulary
