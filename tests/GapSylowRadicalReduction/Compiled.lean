import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sylow subgroups and squarefree parameters.
Regenerate the pin with

    lake exe leanify prepare tests/GapSylowRadicalReduction/article.tex --lean tests/GapSylowRadicalReduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSylowRadicalReduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSylowRadicalReduction "article.tex" "fnv1a64:650cc9b8b063229d" with GapSylowRadicalReduction.vocabulary
