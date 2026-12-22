import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Words in coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapMulCoproductWords/article.tex --lean tests/GapMulCoproductWords/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMulCoproductWords.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMulCoproductWords "article.tex" "fnv1a64:07f7cc57163daffe" with GapMulCoproductWords.vocabulary
