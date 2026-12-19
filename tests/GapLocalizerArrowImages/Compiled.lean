import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of morphisms under a map of localizers.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizerArrowImages/article.tex --lean tests/GapLocalizerArrowImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizerArrowImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizerArrowImages "article.tex" "fnv1a64:8abd2ba7cd0ab9fc" with GapLocalizerArrowImages.vocabulary
