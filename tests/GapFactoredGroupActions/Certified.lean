import GapFactoredGroupActions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFactoredGroupActions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFactoredGroupActions "article.tex" using GapFactoredGroupActions.Proofs
