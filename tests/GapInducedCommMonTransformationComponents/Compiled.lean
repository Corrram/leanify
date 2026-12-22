import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of an induced transformation on commutative monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedCommMonTransformationComponents/article.tex --lean tests/GapInducedCommMonTransformationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedCommMonTransformationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedCommMonTransformationComponents "article.tex" "fnv1a64:2bcb1e759dd0d13f" with GapInducedCommMonTransformationComponents.vocabulary
