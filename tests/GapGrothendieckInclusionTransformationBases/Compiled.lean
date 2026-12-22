import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of a component between fiber inclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckInclusionTransformationBases/article.tex --lean tests/GapGrothendieckInclusionTransformationBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckInclusionTransformationBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckInclusionTransformationBases "article.tex" "fnv1a64:2758b077dbf178e9" with GapGrothendieckInclusionTransformationBases.vocabulary
