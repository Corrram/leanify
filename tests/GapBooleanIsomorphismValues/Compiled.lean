import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Boolean rings and algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapBooleanIsomorphismValues/article.tex --lean tests/GapBooleanIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBooleanIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBooleanIsomorphismValues "article.tex" "fnv1a64:100d09d3771d0bbe" with GapBooleanIsomorphismValues.vocabulary
