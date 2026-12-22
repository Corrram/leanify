import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components in ideal decompositions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealComponents/article.tex --lean tests/GapIdealComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealComponents "article.tex" "fnv1a64:86d7836c6cb670c9" with GapIdealComponents.vocabulary
