import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Subobjects and quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianSubobjectDualities/article.tex --lean tests/GapAbelianSubobjectDualities/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianSubobjectDualities.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianSubobjectDualities "article.tex" "fnv1a64:92adf59e7a8737aa" with GapAbelianSubobjectDualities.vocabulary
