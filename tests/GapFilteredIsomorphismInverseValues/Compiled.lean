import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting a filtration on an inverse isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredIsomorphismInverseValues/article.tex --lean tests/GapFilteredIsomorphismInverseValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredIsomorphismInverseValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredIsomorphismInverseValues "article.tex" "fnv1a64:bd2b08c4fbac4e3a" with GapFilteredIsomorphismInverseValues.vocabulary
