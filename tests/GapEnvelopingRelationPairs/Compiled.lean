import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations and weights.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnvelopingRelationPairs/article.tex --lean tests/GapEnvelopingRelationPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnvelopingRelationPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnvelopingRelationPairs "article.tex" "fnv1a64:314f20145c8366ae" with GapEnvelopingRelationPairs.vocabulary
