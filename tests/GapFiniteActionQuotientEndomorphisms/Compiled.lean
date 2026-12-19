import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endomorphisms induced on finite quotient actions.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteActionQuotientEndomorphisms/article.tex --lean tests/GapFiniteActionQuotientEndomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteActionQuotientEndomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteActionQuotientEndomorphisms "article.tex" "fnv1a64:b727d93b552eb546" with GapFiniteActionQuotientEndomorphisms.vocabulary
