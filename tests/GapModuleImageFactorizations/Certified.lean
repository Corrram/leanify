import GapModuleImageFactorizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleImageFactorizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleImageFactorizations "article.tex" using GapModuleImageFactorizations.Proofs
