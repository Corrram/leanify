import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Words on combinatorial lines and subspaces.
Regenerate the pin with

    lake exe leanify prepare tests/GapCombinatorialWordPatterns/article.tex --lean tests/GapCombinatorialWordPatterns/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCombinatorialWordPatterns.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCombinatorialWordPatterns "article.tex" "fnv1a64:b824dd192917036c" with GapCombinatorialWordPatterns.vocabulary
