import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusion of submonoid functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubmonoidFunctors/article.tex --lean tests/GapSubmonoidFunctors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubmonoidFunctors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubmonoidFunctors "article.tex" "fnv1a64:8da980a66e00f2e5" with GapSubmonoidFunctors.vocabulary
