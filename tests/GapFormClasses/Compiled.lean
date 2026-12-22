import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Families of modular and cusp forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormClasses/article.tex --lean tests/GapFormClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormClasses "article.tex" "fnv1a64:a9a1c760faacb040" with GapFormClasses.vocabulary
