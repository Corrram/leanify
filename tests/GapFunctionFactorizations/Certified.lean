import GapFunctionFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFunctionFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFunctionFactorizations "article.tex" using GapFunctionFactorizations.Proofs
