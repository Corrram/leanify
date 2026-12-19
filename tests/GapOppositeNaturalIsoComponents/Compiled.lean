import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a component after removing opposites.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeNaturalIsoComponents/article.tex --lean tests/GapOppositeNaturalIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeNaturalIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeNaturalIsoComponents "article.tex" "fnv1a64:557be43e98464d5d" with GapOppositeNaturalIsoComponents.vocabulary
