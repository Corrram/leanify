import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences from changing the right functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaRightEquivalence/article.tex --lean tests/GapRestrictedCommaRightEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaRightEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaRightEquivalence "article.tex" "fnv1a64:80e272471477d5f2" with GapRestrictedCommaRightEquivalence.vocabulary
