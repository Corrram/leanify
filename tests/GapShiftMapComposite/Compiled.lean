import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shifting a composite gives the composite of the shifted maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftMapComposite/article.tex --lean tests/GapShiftMapComposite/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftMapComposite.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftMapComposite "article.tex" "fnv1a64:e573d291819df691" with GapShiftMapComposite.vocabulary
