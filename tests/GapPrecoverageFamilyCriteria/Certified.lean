import GapPrecoverageFamilyCriteria.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrecoverageFamilyCriteria.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrecoverageFamilyCriteria "article.tex" using GapPrecoverageFamilyCriteria.Proofs
