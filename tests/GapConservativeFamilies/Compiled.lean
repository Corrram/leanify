import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conservative families of functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapConservativeFamilies/article.tex --lean tests/GapConservativeFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConservativeFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConservativeFamilies "article.tex" "fnv1a64:272c4d138ba96749" with GapConservativeFamilies.vocabulary
