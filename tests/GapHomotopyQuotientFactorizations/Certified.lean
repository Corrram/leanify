import GapHomotopyQuotientFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomotopyQuotientFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomotopyQuotientFactorizations "article.tex" using GapHomotopyQuotientFactorizations.Proofs
