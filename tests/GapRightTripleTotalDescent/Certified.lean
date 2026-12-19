import GapRightTripleTotalDescent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightTripleTotalDescent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightTripleTotalDescent "article.tex" using GapRightTripleTotalDescent.Proofs
