import GapZeroArrowFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapZeroArrowFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapZeroArrowFactorizations "article.tex" using GapZeroArrowFactorizations.Proofs
