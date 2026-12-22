import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of families on presieves.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappedPresieveFamilies/article.tex --lean tests/GapMappedPresieveFamilies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappedPresieveFamilies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappedPresieveFamilies "article.tex" "fnv1a64:e65af8676ab095d4" with GapMappedPresieveFamilies.vocabulary
