import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Local inversion transported along an isomorphism of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalIsomorphismTransport/article.tex --lean tests/GapLocalIsomorphismTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalIsomorphismTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalIsomorphismTransport "article.tex" "fnv1a64:426f48cba45ef828" with GapLocalIsomorphismTransport.vocabulary
