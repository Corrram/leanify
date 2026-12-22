import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting a family retains the specified value.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedPresieveValues/article.tex --lean tests/GapRestrictedPresieveValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedPresieveValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedPresieveValues "article.tex" "fnv1a64:2ab31bbf8403db21" with GapRestrictedPresieveValues.vocabulary
