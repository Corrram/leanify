import GapSquareWhiskerBottomComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSquareWhiskerBottomComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSquareWhiskerBottomComponents "article.tex" using GapSquareWhiskerBottomComponents.Proofs
