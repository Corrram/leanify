import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying arrow of a morphism of group objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupObjectMorphismConstructorValues/article.tex --lean tests/GapGroupObjectMorphismConstructorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupObjectMorphismConstructorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupObjectMorphismConstructorValues "article.tex" "fnv1a64:28e1b4b28e0d086b" with GapGroupObjectMorphismConstructorValues.vocabulary
