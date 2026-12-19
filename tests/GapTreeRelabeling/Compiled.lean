import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition of binary tree relabelings.
Regenerate the pin with

    lake exe leanify prepare tests/GapTreeRelabeling/article.tex --lean tests/GapTreeRelabeling/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTreeRelabeling.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTreeRelabeling "article.tex" "fnv1a64:490851b8d03a38e9" with GapTreeRelabeling.vocabulary
