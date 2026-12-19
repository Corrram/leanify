import GapTwoSquareRightWhiskerValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTwoSquareRightWhiskerValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTwoSquareRightWhiskerValues "article.tex" using GapTwoSquareRightWhiskerValues.Proofs
