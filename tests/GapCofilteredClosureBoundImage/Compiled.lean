import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality at a common lower bound in the cofiltered closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapCofilteredClosureBoundImage/article.tex --lean tests/GapCofilteredClosureBoundImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCofilteredClosureBoundImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCofilteredClosureBoundImage "article.tex" "fnv1a64:917f6c713963033b" with GapCofilteredClosureBoundImage.vocabulary
