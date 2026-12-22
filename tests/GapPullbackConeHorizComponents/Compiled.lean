import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite leg of a horizontal pullback pasting.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackConeHorizComponents/article.tex --lean tests/GapPullbackConeHorizComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackConeHorizComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackConeHorizComponents "article.tex" "fnv1a64:2821ef22642ab4f5" with GapPullbackConeHorizComponents.vocabulary
