import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Forgetting order structure.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndpointStructureRestrictions/article.tex --lean tests/GapEndpointStructureRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndpointStructureRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndpointStructureRestrictions "article.tex" "fnv1a64:702f55de501dffda" with GapEndpointStructureRestrictions.vocabulary
