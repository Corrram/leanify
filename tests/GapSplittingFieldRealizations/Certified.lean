import GapSplittingFieldRealizations.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSplittingFieldRealizations.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSplittingFieldRealizations "article.tex" using GapSplittingFieldRealizations.Proofs
