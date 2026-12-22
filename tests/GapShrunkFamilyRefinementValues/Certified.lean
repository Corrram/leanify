import GapShrunkFamilyRefinementValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapShrunkFamilyRefinementValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapShrunkFamilyRefinementValues "article.tex" using GapShrunkFamilyRefinementValues.Proofs
