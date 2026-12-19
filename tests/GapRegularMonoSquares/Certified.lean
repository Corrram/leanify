import GapRegularMonoSquares.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRegularMonoSquares.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRegularMonoSquares "article.tex" using GapRegularMonoSquares.Proofs
