import GapAddMonCatCompatibleFamilies.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAddMonCatCompatibleFamilies.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAddMonCatCompatibleFamilies "article.tex" using GapAddMonCatCompatibleFamilies.Proofs
