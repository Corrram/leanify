import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first injection after transporting a bifunctor pushout.
Regenerate the pin with

    lake exe leanify prepare tests/GapBifunctorPushoutTransportValues/article.tex --lean tests/GapBifunctorPushoutTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBifunctorPushoutTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBifunctorPushoutTransportValues "article.tex" "fnv1a64:599ec430e66debe7" with GapBifunctorPushoutTransportValues.vocabulary
