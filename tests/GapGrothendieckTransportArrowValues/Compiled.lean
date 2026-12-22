import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The canonical arrow to the transport of an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckTransportArrowValues/article.tex --lean tests/GapGrothendieckTransportArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckTransportArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckTransportArrowValues "article.tex" "fnv1a64:003bd1a793b4b237" with GapGrothendieckTransportArrowValues.vocabulary
