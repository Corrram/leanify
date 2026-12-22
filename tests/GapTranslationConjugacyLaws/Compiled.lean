import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Composing conjugacies between translations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTranslationConjugacyLaws/article.tex --lean tests/GapTranslationConjugacyLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTranslationConjugacyLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTranslationConjugacyLaws "article.tex" "fnv1a64:4b0d5a7d76e53436" with GapTranslationConjugacyLaws.vocabulary
