import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pointwise scalar multiplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleFamilyScalarActions/article.tex --lean tests/GapModuleFamilyScalarActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleFamilyScalarActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleFamilyScalarActions "article.tex" "fnv1a64:1b0712d1c478b7f5" with GapModuleFamilyScalarActions.vocabulary
