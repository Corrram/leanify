import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison on algebras for composed endofunctor maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAlgebraCompositeTransportComponents/article.tex --lean tests/GapAlgebraCompositeTransportComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAlgebraCompositeTransportComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAlgebraCompositeTransportComponents "article.tex" "fnv1a64:085b3ed537cf2793" with GapAlgebraCompositeTransportComponents.vocabulary
