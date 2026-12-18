import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Time bounds for multistack output witnesses.
Regenerate the pin with

    lake exe leanify prepare tests/GapStackOutputWitnessData/article.tex --lean tests/GapStackOutputWitnessData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStackOutputWitnessData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStackOutputWitnessData "article.tex" "fnv1a64:b43d3f31c7477eb0" with GapStackOutputWitnessData.vocabulary
