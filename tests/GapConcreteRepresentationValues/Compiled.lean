import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of a concrete representing bijection.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteRepresentationValues/article.tex --lean tests/GapConcreteRepresentationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteRepresentationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteRepresentationValues "article.tex" "fnv1a64:255a622aba7938d5" with GapConcreteRepresentationValues.vocabulary
