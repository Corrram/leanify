import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functorial legs for discrete diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteFunctorLegs/article.tex --lean tests/GapDiscreteFunctorLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteFunctorLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteFunctorLegs "article.tex" "fnv1a64:fdaff13ca9093951" with GapDiscreteFunctorLegs.vocabulary
