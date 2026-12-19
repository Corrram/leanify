import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Derived and lower central series of Lie ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieIdealFiltrations/article.tex --lean tests/GapLieIdealFiltrations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieIdealFiltrations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieIdealFiltrations "article.tex" "fnv1a64:7ce244071085b15b" with GapLieIdealFiltrations.vocabulary
