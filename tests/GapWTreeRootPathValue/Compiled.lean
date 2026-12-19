import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a labeling on a well founded polynomial tree to the root positions.
Regenerate the pin with

    lake exe leanify prepare tests/GapWTreeRootPathValue/article.tex --lean tests/GapWTreeRootPathValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWTreeRootPathValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWTreeRootPathValue "article.tex" "fnv1a64:b66ae9533db38835" with GapWTreeRootPathValue.vocabulary
