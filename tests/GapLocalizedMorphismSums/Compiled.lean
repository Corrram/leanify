import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Independence of addition in a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedMorphismSums/article.tex --lean tests/GapLocalizedMorphismSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedMorphismSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedMorphismSums "article.tex" "fnv1a64:7725d7771fc4b6aa" with GapLocalizedMorphismSums.vocabulary
