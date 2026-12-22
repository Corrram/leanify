import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Component of the gluing diagram comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGluingDiagramRecovery/article.tex --lean tests/GapGluingDiagramRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGluingDiagramRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGluingDiagramRecovery "article.tex" "fnv1a64:df974b0b3a6fea0e" with GapGluingDiagramRecovery.vocabulary
