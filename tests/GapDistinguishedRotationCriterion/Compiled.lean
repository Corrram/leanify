import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The reconstructed class of distinguished triangles is stable under rotation.
Regenerate the pin with

    lake exe leanify prepare tests/GapDistinguishedRotationCriterion/article.tex --lean tests/GapDistinguishedRotationCriterion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDistinguishedRotationCriterion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDistinguishedRotationCriterion "article.tex" "fnv1a64:943ad27d0ada8c0a" with GapDistinguishedRotationCriterion.vocabulary
