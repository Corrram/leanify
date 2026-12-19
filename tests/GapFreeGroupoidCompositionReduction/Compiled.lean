import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composition relation in the groupoid completion.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidCompositionReduction/article.tex --lean tests/GapFreeGroupoidCompositionReduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidCompositionReduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidCompositionReduction "article.tex" "fnv1a64:81116214260781ba" with GapFreeGroupoidCompositionReduction.vocabulary
