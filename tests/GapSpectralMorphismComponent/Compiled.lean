import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying transformation of a compatible spectral morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpectralMorphismComponent/article.tex --lean tests/GapSpectralMorphismComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpectralMorphismComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpectralMorphismComponent "article.tex" "fnv1a64:d4584ac13b84f276" with GapSpectralMorphismComponent.vocabulary
