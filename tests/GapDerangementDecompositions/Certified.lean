import GapDerangementDecompositions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDerangementDecompositions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDerangementDecompositions "article.tex" using GapDerangementDecompositions.Proofs
