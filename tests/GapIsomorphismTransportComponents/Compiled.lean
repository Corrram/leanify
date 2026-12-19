import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of an isomorphism along two isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapIsomorphismTransportComponents/article.tex --lean tests/GapIsomorphismTransportComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIsomorphismTransportComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIsomorphismTransportComponents "article.tex" "fnv1a64:2b0885a69160dcb6" with GapIsomorphismTransportComponents.vocabulary
