import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of mapping cone morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeMorphismValues/article.tex --lean tests/GapConeMorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeMorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeMorphismValues "article.tex" "fnv1a64:7944b772cbe40f94" with GapConeMorphismValues.vocabulary
