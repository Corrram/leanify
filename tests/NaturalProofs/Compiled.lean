import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of how far an assumption reaches in a proof and in a result (docs/writing.md, "Proofs" and
"Natural wordings"): words in front of a claim that claim nothing, cases, headings, contradictions,
objects chosen in one part of a proof, converses, `In both cases` and `Equality holds`. Where the
words do not say what still holds, the findings in `check.txt` say what to write. After editing the
article, run

    lake exe leanify prepare tests/NaturalProofs/article.tex --lean tests/NaturalProofs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and five fields. -/
def NaturalProofs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["numbers", "series", "realsets", "realfunctions", "structures"]

#leanify_article NaturalProofs "article.tex" "fnv1a64:0ffa0c27fc03dd86" with NaturalProofs.vocabulary
