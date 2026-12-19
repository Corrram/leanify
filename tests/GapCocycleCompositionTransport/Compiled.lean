import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composition with homogeneous cocycles.
Regenerate the pin with

    lake exe leanify prepare tests/GapCocycleCompositionTransport/article.tex --lean tests/GapCocycleCompositionTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCocycleCompositionTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCocycleCompositionTransport "article.tex" "fnv1a64:97203863b07a8960" with GapCocycleCompositionTransport.vocabulary
