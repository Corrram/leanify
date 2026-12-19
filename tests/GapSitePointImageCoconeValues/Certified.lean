import GapSitePointImageCoconeValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSitePointImageCoconeValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSitePointImageCoconeValues "article.tex" using GapSitePointImageCoconeValues.Proofs
