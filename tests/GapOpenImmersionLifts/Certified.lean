import GapOpenImmersionLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOpenImmersionLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOpenImmersionLifts "article.tex" using GapOpenImmersionLifts.Proofs
