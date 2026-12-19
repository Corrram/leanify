import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing a grading along equal functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradingChangeComponents/article.tex --lean tests/GapGradingChangeComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradingChangeComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradingChangeComponents "article.tex" "fnv1a64:9a4471a1e00793dc" with GapGradingChangeComponents.vocabulary
