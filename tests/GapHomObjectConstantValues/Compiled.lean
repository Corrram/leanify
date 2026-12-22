import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): An ordinary transformation as a constant family of morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapHomObjectConstantValues/article.tex --lean tests/GapHomObjectConstantValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHomObjectConstantValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHomObjectConstantValues "article.tex" "fnv1a64:79144b6cdfdf4311" with GapHomObjectConstantValues.vocabulary
