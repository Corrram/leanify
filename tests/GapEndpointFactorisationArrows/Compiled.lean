import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring an arrow through its endpoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndpointFactorisationArrows/article.tex --lean tests/GapEndpointFactorisationArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndpointFactorisationArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndpointFactorisationArrows "article.tex" "fnv1a64:2955d206ae9a1d52" with GapEndpointFactorisationArrows.vocabulary
