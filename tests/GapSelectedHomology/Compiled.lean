import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Homology of a short complex with a zero differential.
Regenerate the pin with

    lake exe leanify prepare tests/GapSelectedHomology/article.tex --lean tests/GapSelectedHomology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSelectedHomology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSelectedHomology "article.tex" "fnv1a64:eb3f0f3dcbb1ab6e" with GapSelectedHomology.vocabulary
