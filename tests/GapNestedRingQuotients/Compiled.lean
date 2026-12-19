import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Iterated quotients and quotient isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapNestedRingQuotients/article.tex --lean tests/GapNestedRingQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNestedRingQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNestedRingQuotients "article.tex" "fnv1a64:977ffab66633fa24" with GapNestedRingQuotients.vocabulary
