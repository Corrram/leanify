import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a composite of maps of bipointed sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapBipointedCompositeValues/article.tex --lean tests/GapBipointedCompositeValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBipointedCompositeValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBipointedCompositeValues "article.tex" "fnv1a64:c1809b42af93913d" with GapBipointedCompositeValues.vocabulary
