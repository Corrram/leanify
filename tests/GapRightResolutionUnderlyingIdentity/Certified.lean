import GapRightResolutionUnderlyingIdentity.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRightResolutionUnderlyingIdentity.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRightResolutionUnderlyingIdentity "article.tex" using GapRightResolutionUnderlyingIdentity.Proofs
