import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The adjunct of a morphism out of the fiber.
Regenerate the pin with

    lake exe leanify prepare tests/GapSkyscraperAdjunctionMorphismValues/article.tex --lean tests/GapSkyscraperAdjunctionMorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSkyscraperAdjunctionMorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSkyscraperAdjunctionMorphismValues "article.tex" "fnv1a64:42f8bb4814ba80bf" with GapSkyscraperAdjunctionMorphismValues.vocabulary
