import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite leg of a vertical pullback pasting.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackConeVertComponents/article.tex --lean tests/GapPullbackConeVertComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackConeVertComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackConeVertComponents "article.tex" "fnv1a64:77fe09c464d6efd9" with GapPullbackConeVertComponents.vocabulary
