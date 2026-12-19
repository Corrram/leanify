import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transporting homology presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedHomologyPresentations/article.tex --lean tests/GapTransportedHomologyPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedHomologyPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedHomologyPresentations "article.tex" "fnv1a64:6403613dd8d1d680" with GapTransportedHomologyPresentations.vocabulary
