import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Elements of the representable family of a cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentableCoconeFamilyValues/article.tex --lean tests/GapRepresentableCoconeFamilyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentableCoconeFamilyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentableCoconeFamilyValues "article.tex" "fnv1a64:2fc64d820f015dbe" with GapRepresentableCoconeFamilyValues.vocabulary
