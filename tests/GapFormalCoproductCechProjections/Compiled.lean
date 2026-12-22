import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The projections of the formal coproduct Cech nerve.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductCechProjections/article.tex --lean tests/GapFormalCoproductCechProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductCechProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductCechProjections "article.tex" "fnv1a64:745ee8ea1125529f" with GapFormalCoproductCechProjections.vocabulary
