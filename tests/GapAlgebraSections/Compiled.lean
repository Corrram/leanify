import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localizations, sections and operators.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraSections/article.tex --lean tests/GapAlgebraSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraSections "article.tex" "fnv1a64:c2c20f32d06dc60e" with GapAlgebraSections.vocabulary
