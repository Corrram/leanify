import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pullback compatibility of restrictions of a section.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresieveSectionPullbackCompatibility/article.tex --lean tests/GapPresieveSectionPullbackCompatibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresieveSectionPullbackCompatibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresieveSectionPullbackCompatibility "article.tex" "fnv1a64:a1186e9b28796bb2" with GapPresieveSectionPullbackCompatibility.vocabulary
