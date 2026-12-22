import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a two isomorphism of categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapCatTwoIsomorphismValues/article.tex --lean tests/GapCatTwoIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCatTwoIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCatTwoIsomorphismValues "article.tex" "fnv1a64:87fb51fb6cce9214" with GapCatTwoIsomorphismValues.vocabulary
