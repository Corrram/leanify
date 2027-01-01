import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of formulas and phrases with two readings, where another place of the text says which one is
meant: open intervals that are written as pairs, the letter $e$ in a set, `the only one`, values and
bounds of letters in force, notations with a letter of the text, and the notions of an appendix
beside the words of the text (docs/writing.md, "Natural wordings"). After editing the article, run

    lake exe leanify prepare tests/NaturalIntervals/article.tex --lean tests/NaturalIntervals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and four fields. -/
def NaturalIntervals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "realsets", "realfunctions", "unitsquare"]

#leanify_article NaturalIntervals "article.tex" "fnv1a64:4f946e07d7f6b42e" with NaturalIntervals.vocabulary
