import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating sheaves and presheaves of modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleSheafValues/article.tex --lean tests/GapModuleSheafValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleSheafValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleSheafValues "article.tex" "fnv1a64:cc27c82ca361b530" with GapModuleSheafValues.vocabulary
