import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Principal segments and their ranges.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrincipalSegmentActions/article.tex --lean tests/GapPrincipalSegmentActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrincipalSegmentActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrincipalSegmentActions "article.tex" "fnv1a64:1ff7b87441056331" with GapPrincipalSegmentActions.vocabulary
