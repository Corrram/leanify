import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Order isomorphisms in concrete categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapBooleanOrderIsomorphisms/article.tex --lean tests/GapBooleanOrderIsomorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBooleanOrderIsomorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBooleanOrderIsomorphisms "article.tex" "fnv1a64:ddeb0fccdbd207ce" with GapBooleanOrderIsomorphisms.vocabulary
