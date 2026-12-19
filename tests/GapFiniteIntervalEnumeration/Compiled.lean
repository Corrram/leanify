import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Membership in the prescribed finite half open interval.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteIntervalEnumeration/article.tex --lean tests/GapFiniteIntervalEnumeration/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteIntervalEnumeration.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteIntervalEnumeration "article.tex" "fnv1a64:cd9da492a6bfb6ca" with GapFiniteIntervalEnumeration.vocabulary
