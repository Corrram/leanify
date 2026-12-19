import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The leg of a reflexive coequalizer diagram.
Regenerate the pin with

    lake exe leanify prepare tests/GapReflexiveCoequalizerLegs/article.tex --lean tests/GapReflexiveCoequalizerLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReflexiveCoequalizerLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReflexiveCoequalizerLegs "article.tex" "fnv1a64:0fa2771788407f0e" with GapReflexiveCoequalizerLegs.vocabulary
