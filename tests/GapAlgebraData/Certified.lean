import GapAlgebraData.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgebraData.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgebraData "article.tex" using GapAlgebraData.Proofs
