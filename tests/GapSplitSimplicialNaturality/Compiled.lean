import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The degreewise inclusion square of a map of split simplicial objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplitSimplicialNaturality/article.tex --lean tests/GapSplitSimplicialNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplitSimplicialNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplitSimplicialNaturality "article.tex" "fnv1a64:2ddc87b698fb181a" with GapSplitSimplicialNaturality.vocabulary
