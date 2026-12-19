import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The element of the initial object associated to a corepresenting object.
Regenerate the pin with

    lake exe leanify prepare tests/GapCorepresentableInitialElementValues/article.tex --lean tests/GapCorepresentableInitialElementValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCorepresentableInitialElementValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCorepresentableInitialElementValues "article.tex" "fnv1a64:e90db379c790f7dc" with GapCorepresentableInitialElementValues.vocabulary
