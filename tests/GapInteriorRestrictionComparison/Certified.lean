import GapInteriorRestrictionComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInteriorRestrictionComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInteriorRestrictionComparison "article.tex" using GapInteriorRestrictionComparison.Proofs
