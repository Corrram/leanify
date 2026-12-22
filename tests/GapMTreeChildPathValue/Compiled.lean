import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a labeling on a possibly infinite polynomial tree to the selected branch.
Regenerate the pin with

    lake exe leanify prepare tests/GapMTreeChildPathValue/article.tex --lean tests/GapMTreeChildPathValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMTreeChildPathValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMTreeChildPathValue "article.tex" "fnv1a64:590f93edca0ab4c2" with GapMTreeChildPathValue.vocabulary
