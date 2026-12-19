import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Componentwise factorization through an effective epimorphic family.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveFamilyDescentComponent/article.tex --lean tests/GapEffectiveFamilyDescentComponent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveFamilyDescentComponent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveFamilyDescentComponent "article.tex" "fnv1a64:0f2aaf617c2c82c5" with GapEffectiveFamilyDescentComponent.vocabulary
