import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a cocone morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoconeArrowMorphisms/article.tex --lean tests/GapCoconeArrowMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoconeArrowMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoconeArrowMorphisms "article.tex" "fnv1a64:66ab59d169aa2cf6" with GapCoconeArrowMorphisms.vocabulary
