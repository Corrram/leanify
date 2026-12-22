import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending scalars on a coefficient model.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoefficientExtension/article.tex --lean tests/GapCoefficientExtension/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoefficientExtension.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoefficientExtension "article.tex" "fnv1a64:6c9326bd295885ea" with GapCoefficientExtension.vocabulary
