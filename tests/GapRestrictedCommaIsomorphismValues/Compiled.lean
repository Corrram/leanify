import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms lift to restricted comma categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaIsomorphismValues/article.tex --lean tests/GapRestrictedCommaIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaIsomorphismValues "article.tex" "fnv1a64:df1bf66845d7b407" with GapRestrictedCommaIsomorphismValues.vocabulary
