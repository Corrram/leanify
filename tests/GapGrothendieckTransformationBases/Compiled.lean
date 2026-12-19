import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base of a covariant Grothendieck comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckTransformationBases/article.tex --lean tests/GapGrothendieckTransformationBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckTransformationBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckTransformationBases "article.tex" "fnv1a64:b18ccee30764e5cd" with GapGrothendieckTransformationBases.vocabulary
