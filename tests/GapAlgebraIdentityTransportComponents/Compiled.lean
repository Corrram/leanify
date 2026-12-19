import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The algebra comparison over the identity transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraIdentityTransportComponents/article.tex --lean tests/GapAlgebraIdentityTransportComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraIdentityTransportComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraIdentityTransportComponents "article.tex" "fnv1a64:69c7c8068550b53b" with GapAlgebraIdentityTransportComponents.vocabulary
