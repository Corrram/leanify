import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of sentences of several statements (docs/writing.md, "Statements made of statements" and
"Letters that several sentences share"): how far what stands in front of the first statement
reaches, statements with a range or a condition of their own on the same letter, the grouping of
`A and B if and only if C`, and displays of several formulas with words and ranges between them.
Where the words leave it open, the findings in `check.txt` say what to write. After editing the
article, run

    lake exe leanify prepare tests/NaturalStatements/article.tex --lean tests/NaturalStatements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and five fields. -/
def NaturalStatements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "polynomials"]

#leanify_article NaturalStatements "article.tex" "fnv1a64:72b522e69ed0865a" with NaturalStatements.vocabulary
