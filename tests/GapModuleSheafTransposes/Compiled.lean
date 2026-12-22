import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transposes under sheafification.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafTransposes/article.tex --lean tests/GapModuleSheafTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafTransposes "article.tex" "fnv1a64:e8f361acae1c9e30" with GapModuleSheafTransposes.vocabulary
