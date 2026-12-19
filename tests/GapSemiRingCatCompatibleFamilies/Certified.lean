import GapSemiRingCatCompatibleFamilies.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSemiRingCatCompatibleFamilies.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSemiRingCatCompatibleFamilies "article.tex" using GapSemiRingCatCompatibleFamilies.Proofs
