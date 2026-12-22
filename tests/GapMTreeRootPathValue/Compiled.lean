import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a labeling on a possibly infinite polynomial tree to the root positions.
Regenerate the pin with

    lake exe leanify prepare tests/GapMTreeRootPathValue/article.tex --lean tests/GapMTreeRootPathValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMTreeRootPathValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMTreeRootPathValue "article.tex" "fnv1a64:346ef2346756c845" with GapMTreeRootPathValue.vocabulary
