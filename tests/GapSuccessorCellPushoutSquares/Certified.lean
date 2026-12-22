import GapSuccessorCellPushoutSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSuccessorCellPushoutSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSuccessorCellPushoutSquares "article.tex" using GapSuccessorCellPushoutSquares.Proofs
