import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Viewing a transformation of exact functors as an additive transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapExactAdditiveMorphismValues/article.tex --lean tests/GapExactAdditiveMorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExactAdditiveMorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExactAdditiveMorphismValues "article.tex" "fnv1a64:bdc952c449438932" with GapExactAdditiveMorphismValues.vocabulary
