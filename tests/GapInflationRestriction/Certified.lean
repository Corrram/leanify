import GapInflationRestriction.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInflationRestriction.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInflationRestriction "article.tex" using GapInflationRestriction.Proofs
