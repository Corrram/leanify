import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restriction of a labeling on a well founded polynomial tree to the selected branch.
Regenerate the pin with

    lake exe leanify prepare tests/GapWTreeChildPathValue/article.tex --lean tests/GapWTreeChildPathValue/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWTreeChildPathValue.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWTreeChildPathValue "article.tex" "fnv1a64:335632c7ca7a4178" with GapWTreeChildPathValue.vocabulary
