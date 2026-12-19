import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting an isomorphism to a full subcategory.
Regenerate the pin with

    lake exe leanify prepare tests/GapFullSubcategoryIsomorphismValues/article.tex --lean tests/GapFullSubcategoryIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFullSubcategoryIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFullSubcategoryIsomorphismValues "article.tex" "fnv1a64:13ac424e1a9c88eb" with GapFullSubcategoryIsomorphismValues.vocabulary
