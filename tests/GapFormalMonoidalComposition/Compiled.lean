import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Monoidal composition before quotienting.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalMonoidalComposition/article.tex --lean tests/GapFormalMonoidalComposition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalMonoidalComposition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalMonoidalComposition "article.tex" "fnv1a64:d53dd736443ca320" with GapFormalMonoidalComposition.vocabulary
