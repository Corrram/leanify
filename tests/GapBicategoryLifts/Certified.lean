import GapBicategoryLifts.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBicategoryLifts.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBicategoryLifts "article.tex" using GapBicategoryLifts.Proofs
