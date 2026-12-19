import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Equivalences from changing the left functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaLeftEquivalence/article.tex --lean tests/GapRestrictedCommaLeftEquivalence/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaLeftEquivalence.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaLeftEquivalence "article.tex" "fnv1a64:08881fb56a74f594" with GapRestrictedCommaLeftEquivalence.vocabulary
