import GapSeparatedMatchingFamilyValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSeparatedMatchingFamilyValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSeparatedMatchingFamilyValues "article.tex" using GapSeparatedMatchingFamilyValues.Proofs
