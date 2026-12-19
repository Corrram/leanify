import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Presentations of the ideal class group.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealClassPresentations/article.tex --lean tests/GapIdealClassPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealClassPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealClassPresentations "article.tex" "fnv1a64:2afe8c0ba56bb386" with GapIdealClassPresentations.vocabulary
