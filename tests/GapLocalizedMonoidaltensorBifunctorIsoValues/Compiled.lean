import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverting the localized tensor comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizedMonoidaltensorBifunctorIsoValues/article.tex --lean tests/GapLocalizedMonoidaltensorBifunctorIsoValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizedMonoidaltensorBifunctorIsoValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizedMonoidaltensorBifunctorIsoValues "article.tex" "fnv1a64:8b3ad5aba23e890d" with GapLocalizedMonoidaltensorBifunctorIsoValues.vocabulary
