import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The pairs identified in the pushout of two maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushoutRepresentativeIdentification/article.tex --lean tests/GapPushoutRepresentativeIdentification/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushoutRepresentativeIdentification.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushoutRepresentativeIdentification "article.tex" "fnv1a64:ed732d2cabb5f4ca" with GapPushoutRepresentativeIdentification.vocabulary
