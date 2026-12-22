import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying limit presentation after transport along an isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapObjectPropertyLimitTransportValues/article.tex --lean tests/GapObjectPropertyLimitTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapObjectPropertyLimitTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapObjectPropertyLimitTransportValues "article.tex" "fnv1a64:da56fd748d5dc733" with GapObjectPropertyLimitTransportValues.vocabulary
