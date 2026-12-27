import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of how far a word reaches inside one sentence (docs/writing.md, "Statements made of
statements", "Negated lists" and "What a range or a condition is about"): `not` in front of several
words, `and` and `or` in the condition of another sentence, a condition behind a range, a range
behind several adjectives or behind an existence, an exponent behind an expectation. Sentences with
two meanings stand beside the ones that are read: the findings in `check.txt` say what to write.
After editing the article, run

    lake exe leanify prepare tests/NaturalScope/article.tex --lean tests/NaturalScope/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and seven fields. -/
def NaturalScope.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "polynomials", "calculus",
    "randomvariables"]

#leanify_article NaturalScope "article.tex" "fnv1a64:3dc4b03d85d897a8" with NaturalScope.vocabulary
