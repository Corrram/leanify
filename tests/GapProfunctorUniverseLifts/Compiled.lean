import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise universe lift of a profunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapProfunctorUniverseLifts/article.tex --lean tests/GapProfunctorUniverseLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProfunctorUniverseLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProfunctorUniverseLifts "article.tex" "fnv1a64:08ecbda18f00ef4c" with GapProfunctorUniverseLifts.vocabulary
