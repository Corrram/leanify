import GapPrecoverageWeakenFamilyValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPrecoverageWeakenFamilyValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPrecoverageWeakenFamilyValues "article.tex" using GapPrecoverageWeakenFamilyValues.Proofs
