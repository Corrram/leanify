import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localizers for complexes of injectives.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainLocalizers/article.tex --lean tests/GapCochainLocalizers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainLocalizers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainLocalizers "article.tex" "fnv1a64:cfc4accfc1cb1234" with GapCochainLocalizers.vocabulary
