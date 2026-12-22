import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Words in coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapAddCoproductWords/article.tex --lean tests/GapAddCoproductWords/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAddCoproductWords.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAddCoproductWords "article.tex" "fnv1a64:0e00726a1e8e7bf4" with GapAddCoproductWords.vocabulary
