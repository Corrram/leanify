import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The actions of the enriched hom bifunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedHomActions/article.tex --lean tests/GapEnrichedHomActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedHomActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedHomActions "article.tex" "fnv1a64:96c541f9409301a8" with GapEnrichedHomActions.vocabulary
