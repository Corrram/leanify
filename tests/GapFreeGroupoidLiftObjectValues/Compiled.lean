import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The free groupoid lift on a generator.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeGroupoidLiftObjectValues/article.tex --lean tests/GapFreeGroupoidLiftObjectValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeGroupoidLiftObjectValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeGroupoidLiftObjectValues "article.tex" "fnv1a64:572b51ddb973677f" with GapFreeGroupoidLiftObjectValues.vocabulary
