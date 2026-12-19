import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A formal arrow in a free bicategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategoryIdentityRepresentatives/article.tex --lean tests/GapFreeBicategoryIdentityRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategoryIdentityRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategoryIdentityRepresentatives "article.tex" "fnv1a64:85564f0905a86b96" with GapFreeBicategoryIdentityRepresentatives.vocabulary
