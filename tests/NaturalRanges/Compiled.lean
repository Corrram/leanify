import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the values that a letter ranges over when the text gives it no domain: those at which its
terms exist, wherever the terms stand (in the statement, in a condition, in the bound of another
letter, in the phrase of an object). And of the letters that a phrase introduces for itself alone
(docs/writing.md, "Letters that nothing introduces"). After editing the article, run

    lake exe leanify prepare tests/NaturalRanges/article.tex --lean tests/NaturalRanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and four fields. -/
def NaturalRanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions"]

#leanify_article NaturalRanges "article.tex" "fnv1a64:e87f28eb134a8729" with NaturalRanges.vocabulary
