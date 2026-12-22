import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A matching family as an element of the plus construction.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcretePlusRepresentativeValues/article.tex --lean tests/GapConcretePlusRepresentativeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcretePlusRepresentativeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcretePlusRepresentativeValues "article.tex" "fnv1a64:38cf0c4738aaca2b" with GapConcretePlusRepresentativeValues.vocabulary
