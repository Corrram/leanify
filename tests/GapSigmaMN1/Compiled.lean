import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The disjoint union of a family of subsets of a set as a type that the reading builds (batch MN, 2026-12-10): the index and the element of an element, the element at an index with a value, the element of a point in one member only, and the fibres of a map.
Regenerate the pin with

    lake exe leanify prepare tests/GapSigmaMN1/article.tex --lean tests/GapSigmaMN1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSigmaMN1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSigmaMN1 "article.tex" "fnv1a64:7503199fcb47dabf" with GapSigmaMN1.vocabulary
