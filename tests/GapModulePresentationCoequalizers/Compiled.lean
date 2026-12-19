import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The presentation as a coequalizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePresentationCoequalizers/article.tex --lean tests/GapModulePresentationCoequalizers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePresentationCoequalizers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePresentationCoequalizers "article.tex" "fnv1a64:9e298c9d2ad0533c" with GapModulePresentationCoequalizers.vocabulary
