import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying presheaf isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeneralDenseSheafIsomorphismValues/article.tex --lean tests/GapGeneralDenseSheafIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeneralDenseSheafIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeneralDenseSheafIsomorphismValues "article.tex" "fnv1a64:f0e75d60c310528b" with GapGeneralDenseSheafIsomorphismValues.vocabulary
