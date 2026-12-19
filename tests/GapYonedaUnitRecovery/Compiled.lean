import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit recovers a presheaf element.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaUnitRecovery/article.tex --lean tests/GapYonedaUnitRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaUnitRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaUnitRecovery "article.tex" "fnv1a64:af8686d9579b5501" with GapYonedaUnitRecovery.vocabulary
