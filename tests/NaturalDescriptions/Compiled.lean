import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of descriptions with a condition (docs/writing.md, "Descriptions with a condition"): how far
the condition reaches, what the letter of the description stands for, the other places and words of
a description, and the kind of a letter that nothing introduces ("Letters that nothing
introduces"). `scripts/wordings/descriptions.py` generates more of them. After editing the article,
run

    lake exe leanify prepare tests/NaturalDescriptions/article.tex --lean tests/NaturalDescriptions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and three fields. -/
def NaturalDescriptions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "realsets", "realfunctions"]

#leanify_article NaturalDescriptions "article.tex" "fnv1a64:df41d9910383f19c" with NaturalDescriptions.vocabulary
