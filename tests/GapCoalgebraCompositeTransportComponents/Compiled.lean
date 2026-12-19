import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison on coalgebras for composed endofunctor maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoalgebraCompositeTransportComponents/article.tex --lean tests/GapCoalgebraCompositeTransportComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoalgebraCompositeTransportComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoalgebraCompositeTransportComponents "article.tex" "fnv1a64:7ae1d661a1d3b627" with GapCoalgebraCompositeTransportComponents.vocabulary
