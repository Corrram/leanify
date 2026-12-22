import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity under the lifted Yoneda isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalElementLiftedYonedaValues/article.tex --lean tests/GapUniversalElementLiftedYonedaValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalElementLiftedYonedaValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalElementLiftedYonedaValues "article.tex" "fnv1a64:204d70200bf874b4" with GapUniversalElementLiftedYonedaValues.vocabulary
