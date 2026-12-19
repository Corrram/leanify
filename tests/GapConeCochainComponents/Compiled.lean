import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of mapping cone and cocone cochains.
Regenerate the pin with

    lake exe leanify prepare tests/GapConeCochainComponents/article.tex --lean tests/GapConeCochainComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConeCochainComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConeCochainComponents "article.tex" "fnv1a64:ef41bba61fa84f98" with GapConeCochainComponents.vocabulary
