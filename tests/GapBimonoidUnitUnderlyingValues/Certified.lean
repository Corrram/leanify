import GapBimonoidUnitUnderlyingValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBimonoidUnitUnderlyingValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBimonoidUnitUnderlyingValues "article.tex" using GapBimonoidUnitUnderlyingValues.Proofs
