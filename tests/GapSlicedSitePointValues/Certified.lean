import GapSlicedSitePointValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSlicedSitePointValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSlicedSitePointValues "article.tex" using GapSlicedSitePointValues.Proofs
