import GapMonCatCompatibleFamilies.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMonCatCompatibleFamilies.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMonCatCompatibleFamilies "article.tex" using GapMonCatCompatibleFamilies.Proofs
