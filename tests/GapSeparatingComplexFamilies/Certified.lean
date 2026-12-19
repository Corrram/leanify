import GapSeparatingComplexFamilies.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSeparatingComplexFamilies.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSeparatingComplexFamilies "article.tex" using GapSeparatingComplexFamilies.Proofs
