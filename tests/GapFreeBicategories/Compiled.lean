import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Length and coherence.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeBicategories/article.tex --lean tests/GapFreeBicategories/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeBicategories.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeBicategories "article.tex" "fnv1a64:9389ec1b27d6718b" with GapFreeBicategories.vocabulary
